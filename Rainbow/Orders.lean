import Rainbow.Subdivide
import Mathlib.Data.Fintype.Sum

noncomputable section
namespace Rainbow.Routes
open Finset Filter
open scoped Classical

variable {A B E V C : Type*} [Fintype A] [Fintype B] [Fintype E]
    {c : V → V → C} {d : ℕ}

/-- Arbitrary edge maps. Equal pairs give parallel edges before subdivision. -/
abbrev Sub (a : E → A) (b : E → B) :=
  Adj (Sum.inl ∘ a : E → A ⊕ B) (Sum.inr ∘ b)

noncomputable def cost (A B E : Type*) [Fintype A] [Fintype B] [Fintype E] :=
  Fintype.card A + Fintype.card B + 3*Fintype.card E

theorem from_grid (sym : ∀ x y, c x y = c y x) {S : Finset V} {t : ℕ}
    (grid : Grid c S d t) (a : E → A) (b : E → B)
    (left : Fintype.card A ≤ 4) (right : Fintype.card B ≤ t)
    (size : cost A B E ≤ d) : Graph.Copy c univ (Sub a b) := by
  classical
  obtain ⟨I,_,hi,J,_,hj,dis,rich⟩ := grid
  obtain ⟨i,_⟩ := card_pos.mp (show 0 < I.card by omega)
  letI : Nonempty V := ⟨i⟩
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := A) (β := ↥I) (by simpa [hi])
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le (α := B) (β := ↥J) (by simpa [hj])
  let h : A ⊕ B → V := Sum.elim (fun x => (f x).val) (fun y => (g y).val)
  have inj : Function.Injective h := by
    rintro (x|x) (y|y) e
    · exact congrArg Sum.inl (f.injective (Subtype.ext e))
    · exact (disjoint_left.mp dis (f x).property
        (show (f x).val ∈ J from (show (f x).val = (g y).val from e).symm ▸ (g y).property)).elim
    · exact (disjoint_left.mp dis (f y).property
        (show (f y).val ∈ J from (show (g x).val = (f y).val from e) ▸ (g x).property)).elim
    exact congrArg Sum.inr (g.injective (Subtype.ext e))
  apply realize_rich (d := d) sym inj
  · exact fun j => rich _ (f (a j)).property _ (g (b j)).property
  simpa [cost] using size

/-- A single vector, before the endpoint maps are chosen. -/
theorem subdivision_budget (t d : ℕ) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop,
    let n := ⌊cubeScale k / L⌋₊
    ∃ w : Fin k → ℕ, (∑ i, w i) = n.choose 2 ∧
      (∃ c : Fin n → Fin n → Fin k, Matches w c) ∧
      ∀ c : Fin n → Fin n → Fin k, Matches w c →
      ∀ (a : E → A) (b : E → B), Fintype.card A ≤ 4 → Fintype.card B ≤ t →
        cost A B E ≤ d → Graph.Copy c univ (Sub a b) := by
  obtain ⟨L,hL,h⟩ := grid_budget d t
  refine ⟨L,hL,?_⟩
  filter_upwards [h] with k hk
  obtain ⟨w,ws,ok,all⟩ := hk
  exact ⟨w,ws,ok,fun c hc => from_grid hc.1 (all c hc)⟩

def Middle {W : Type*} [Fintype W] (G : W → W → Prop) :=
  ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
    IsLeast {n | Graph.Universal univ G k n} N ∧
      cubeScale k / L < N ∧ (N:ℝ) ≤ 12289*cubeScale k

theorem middle_of_obstruction (a : E → A) (b : E → B) (left : Fintype.card A ≤ 4)
    {I : Type*} {x y : I → (A ⊕ B) ⊕ E}
    (paths : Packets univ (Sub a b) x y) (no : ¬ Slots x y) :
    Middle (Sub a b) := by
  classical
  obtain ⟨L,hL,h⟩ := subdivision_budget (A := A) (B := B) (E := E) (Fintype.card B) (cost A B E)
  refine ⟨L,hL,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with k low hk
  have up := obstruction paths no hk
  have ex : ∃ N, Graph.Universal univ (Sub a b) k N := ⟨_,up⟩
  refine ⟨Nat.find ex,Nat.isLeast_find ex,?_,?_⟩
  · have pos : 0 ≤ cubeScale k := Real.rpow_nonneg (by positivity) _
    apply (Nat.floor_lt (by positivity)).mp
    by_contra! le
    obtain ⟨w,ws,_,hit⟩ := low
    obtain ⟨c,sc,m,nc⟩ := Nat.find_spec ex _ le w ws
    exact nc (hit c ⟨sc,m⟩ a b left le_rfl le_rfl)
  have big : 1 ≤ cubeScale k :=
    Real.one_le_rpow (by exact_mod_cast hk) (by norm_num)
  have hn : (Nat.find ex:ℝ) ≤ ↑⌈12288*cubeScale k⌉₊ := Nat.cast_le.mpr (Nat.find_min' ex up)
  have h' := Nat.ceil_lt_add_one (by positivity : 0 ≤ 12288*cubeScale k)
  linarith only [hn,h',big]

theorem middle (a : E → A) (b : E → B) (left : Fintype.card A ≤ 4)
    {U : Finset (A ⊕ B)} (pos : U.Nonempty) (I : Finset E)
    (inside : ∀ i ∈ I, Sum.inl (a i) ∈ U ∧ Sum.inr (b i) ∈ U)
    (busy : 2*U.card ≤ I.card) : Middle (Sub a b) := by
  let l : E → A ⊕ B := Sum.inl ∘ a
  let r : E → A ⊕ B := Sum.inr ∘ b
  have ne : ∀ i, l i ≠ r i := fun _ h => by cases h
  apply middle_of_obstruction a b left (subdivided_paths ne)
  intro sl
  let f : A ⊕ B → (A ⊕ B) ⊕ E := Sum.inl
  have bd := capacity sl (fun i eq => ne i (Sum.inl.inj eq)) (pos.image f) I
    (fun i hi => ⟨mem_image_of_mem f (inside i hi).1,mem_image_of_mem f (inside i hi).2⟩)
  rw [card_image_of_injective _ (show Function.Injective f from fun _ _ e => Sum.inl.inj e)] at bd
  omega

theorem many_edges (a : E → A) (b : E → B) (left : Fintype.card A ≤ 4)
    (pos : 0 < Fintype.card A + Fintype.card B)
    (busy : 2*(Fintype.card A + Fintype.card B) ≤ Fintype.card E) :
    Middle (Sub a b) :=
  middle a b left (U := univ) (card_pos.mp (by simpa using pos)) univ
    (fun _ _ => ⟨mem_univ _,mem_univ _⟩) (by simpa)

abbrev Complete (s t : ℕ) := Sub (Prod.fst : Fin s × Fin t → Fin s) Prod.snd

theorem three_by (t : ℕ) (ht : 6 ≤ t) : Middle (Complete 3 t) := by
  apply many_edges
  · simp
  · simp
  simp only [Fintype.card_prod,Fintype.card_fin]
  omega

theorem four_by (t : ℕ) (ht : 4 ≤ t) : Middle (Complete 4 t) := by
  apply many_edges
  · simp
  · simp
  simp only [Fintype.card_prod,Fintype.card_fin]
  omega

/-- All spokes of a subdivided multistar may have different multiplicities. -/
theorem bundles (p : E → B) (busy : 2*(1+Fintype.card B) ≤ Fintype.card E) :
    Middle (Sub (fun _ => ()) p) := by
  apply many_edges
  · simp
  · simp
  simpa using busy

end Rainbow.Routes

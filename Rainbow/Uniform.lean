import Rainbow.Orders
namespace Rainbow.Routes
open Finset Filter
open scoped Classical

/-- A single realization must work simultaneously for all pole sets
and all collections of paths in every rainbow subgraph. -/
def Safe {V C : Type} (c : V → V → C) :=
  ∀ (W I : Type) (S : Finset W) (G : W → W → Prop) (a b : I → W),
    Graph.Copy c S G → Packets S G a b → ∀ U : Finset W, U.Nonempty →
    ∀ J : Finset I, (∀ i ∈ J, a i ∈ U ∧ b i ∈ U) → J.card < 2*U.card

def Start (k N : ℕ) :=
  ∀ n ≥ N, ∀ w : Fin k → ℕ, (∑ i, w i) = n.choose 2 →
    ∃ c : Fin n → Fin n → Fin k, Matches w c ∧ Safe c

theorem safe_of_fence {V C : Type} [Fintype V] {c : V → V → C} (f : Fence c univ) :
    Safe c := by
  intro W I S G a b copy paths U pos J inside
  have r := routing f copy paths
  obtain ⟨_,_,_,h⟩ := paths
  exact capacity r (fun i => (h i).1) pos J inside

theorem safe_upper (k : ℕ) (hk : 1 ≤ k) : Start k ⌈12288*cubeScale k⌉₊ := by
  intro n hn w hw
  obtain ⟨c,hc,h⟩ := universal_fence (n := n) hk
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn)) hw
  exact ⟨c,hc,safe_of_fence h⟩

theorem safe_lower {k N : ℕ} (h : Start k N) : Graph.Universal univ (Complete 3 6) k N := by
  intro n hn w hw
  obtain ⟨c,⟨sc,m⟩,s⟩ := h n hn w hw
  refine ⟨c,sc,m,fun copy => ?_⟩
  let f : Fin 3 ⊕ Fin 6 → (Fin 3 ⊕ Fin 6) ⊕ Fin 3 × Fin 6 := Sum.inl
  let a : Fin 3 × Fin 6 → Fin 3 ⊕ Fin 6 := Sum.inl ∘ Prod.fst
  let b : Fin 3 × Fin 6 → Fin 3 ⊕ Fin 6 := Sum.inr ∘ Prod.snd
  have ne : ∀ i, a i ≠ b i := fun _ e => by cases e
  have z := s _ _ _ _ _ _ copy (subdivided_paths ne) (univ.image f)
    (univ_nonempty.image f) univ (fun _ _ =>
      ⟨mem_image_of_mem f (mem_univ _),mem_image_of_mem f (mem_univ _)⟩)
  rw [card_image_of_injective _ (show Function.Injective f from fun _ _ e => Sum.inl.inj e)] at z
  simp at z

theorem uniform_order :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
      IsLeast {n | Start k n} N ∧ cubeScale k / L < N ∧ (N:ℝ) ≤ 12289*cubeScale k := by
  obtain ⟨L,hL,h⟩ := three_by 6 le_rfl
  refine ⟨L,hL,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with k low hk
  obtain ⟨M,least,m,_⟩ := low
  have up := safe_upper k hk
  have ex : ∃ N, Start k N := ⟨_,up⟩
  refine ⟨Nat.find ex,Nat.isLeast_find ex,m.trans_le (Nat.cast_le.mpr
    (least.2 (safe_lower (Nat.find_spec ex)))),?_⟩
  have big : 1 ≤ cubeScale k :=
    Real.one_le_rpow (by exact_mod_cast hk) (by norm_num)
  have hn : (Nat.find ex:ℝ) ≤ ↑⌈12288*cubeScale k⌉₊ := Nat.cast_le.mpr (Nat.find_min' ex up)
  have h' := Nat.ceil_lt_add_one (by positivity : 0 ≤ 12288*cubeScale k)
  linarith only [hn,h',big]
end Rainbow.Routes

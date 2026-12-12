import Rainbow.Boundary
noncomputable section
namespace Rainbow.Routes
open Finset Book
open scoped Classical

/-- Deleting vertices of degree at most two is always possible. -/
theorem peel_subdivision {E W : Type*} (a b : E → W) (T : Finset (W ⊕ E)) (pos : T.Nonempty) :
    ∃ x ∈ T, (Book.count T (Adj a b x)) ≤ 2 := by
  by_cases has : ∃ i, Sum.inr i ∈ T
  · obtain ⟨i,hi⟩ := has
    refine ⟨.inr i,hi,?_⟩
    have h : sel T (Adj a b (.inr i)) ⊆ {Sum.inl (a i),Sum.inl (b i)} := by
      rintro (x|y) hy
      · simpa [Adj] using (mem_sel.mp hy).2
      exact ((mem_sel.mp hy).2 : False).elim
    exact (card_le_card h).trans ((card_insert_le _ _).trans (by simp))
  obtain ⟨x,hx⟩ := pos
  refine ⟨x,hx,?_⟩
  have h : sel T (Adj a b x) = ∅ := by
    apply eq_empty_iff_forall_not_mem.mpr
    rintro (y|i) hy
    · cases x with
      | inl z => exact (mem_sel.mp hy).2
      | inr j => exact has ⟨_,hx⟩
    exact has ⟨_,(mem_sel.mp hy).1⟩
  rw [Book.count,h]
  simp

/-- The full graph witnesses the reverse inequality in the degeneracy definition. -/
theorem two_neighbours {s t : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t) (x : Vertex s t) :
    ∃ y z, y ≠ z ∧ Complete s t x y ∧ Complete s t x z := by
  rcases x with (x|x)|⟨i,j⟩
  · exact ⟨.inr (x,⟨0,by omega⟩),.inr (x,⟨1,ht⟩),by simp [Fin.ext_iff],.inl rfl,.inl rfl⟩
  · exact ⟨.inr (⟨0,by omega⟩,x),.inr (⟨1,hs⟩,x),by simp [Fin.ext_iff],.inr rfl,.inr rfl⟩
  exact ⟨.inl (.inl i),.inl (.inr j),by simp,.inl rfl,.inr rfl⟩

namespace Long
abbrev Y (t : ℕ) := Option (Option (Fin t))
abbrev Host (t : ℕ) := Fin t ⊕ Y t
variable {t : ℕ}
noncomputable def a : Host t := .inr none
noncomputable def b : Host t := .inr (some none)
noncomputable def x (i : Fin t) : Host t := .inr (some (some i))
noncomputable def y (i : Fin t) : Host t := .inl i

def Arc (u v : Host t) :=
  ∃ i : Fin t, (u = a ∧ v = x i) ∨ (u = x i ∧ v = y i) ∨ (u = y i ∧ v = b)

def Theta (u v : Host t) := Arc u v ∨ Arc v u

/-- Arbitrarily many internally disjoint three-edge paths can be rainbow
even in the book format. -/
theorem no_length_three_extension (t : ℕ) :
    ∃ c : Host t → Host t → ℕ, (∀ i j, c i j = c j i) ∧
      Fence c univ ∧ Graph.Copy c univ (Theta (t := t)) := by
  let v := fun z : Y t => z.elim t (fun j => j.elim t Fin.val)
  let p (i : Fin t) := 3*i.val+2
  let d (j : Y t) := 3*v j+1
  let q (j : ℕ) := 3*j
  let f (i : Fin t) (j : Y t) := if j = some (some i) then d j else p i
  have fmt : Format Fin.val v p d f := by
    intro i j
    by_cases e : j = some (some i)
    · exact .inr ⟨by simp [e,v,none_elim_eq,some_elim_eq],by simp [f,e]⟩
    exact .inl (by simp [f,e])
  let c := paint p v q f
  have sc : ∀ u w, c u w = c w u := paint_sym p v q f
  have one {u w z l : Host t} (h : Arc u w) (g : Arc z l) (e : c u w = c z l) :
      u = z ∧ w = l := by
    obtain ⟨i,hi⟩ := h
    obtain ⟨j,hj⟩ := g
    rcases hi with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      rcases hj with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp [a,b,x,y,c,paint,v,none_elim_eq,some_elim_eq,f,p,d,q,min_eq_right i.isLt.le,min_eq_right j.isLt.le,
        Fin.ext_iff] at e ⊢ <;> omega
  refine ⟨c,sc,indexed_paint fmt q id q (fun _ _ => rfl),id,fun _ _ _ _ e => e,?_⟩
  intro u _ w _ h z _ l _ g e
  change c u w = c z l at e
  rcases h with h|h <;> rcases g with g|g
  · exact .inl (one h g e)
  · exact .inr (one h g (e.trans (sc z l)))
  · exact .inr (one h g ((sc w u).trans e)).symm
  exact .inl (one h g ((sc w u).trans (e.trans (sc z l)))).symm
end Long
end Rainbow.Routes

import Rainbow.Sharp
import Rainbow.Orders

noncomputable section
namespace Rainbow.Routes
open Finset
open scoped Classical

theorem none_elim_eq {A B : Type*} (b : B) (f : A → B) :
    (none : Option A).elim b f = b := rfl

theorem some_elim_eq {A B : Type*} (a : A) (b : B) (f : A → B) :
    (some a).elim b f = f a := rfl

/-- Equality for every pole count t+1 with t positive. -/
theorem sharp_capacity (t : ℕ) (ht : 0 < t) :
    ∃ a b : Option (Bool × Fin t) → Option (Fin t), (∀ i, a i ≠ b i) ∧
    Fintype.card (Option (Bool × Fin t)) + 1 = 2*Fintype.card (Option (Fin t)) ∧
    InFormat a b := by
  let a := fun _ : Option (Bool × Fin t) => (none : Option (Fin t))
  let b := fun z : Option (Bool × Fin t) => z.elim (some ⟨0,ht⟩) (fun j => some j.2)
  let r := fun z : Option (Fin t) => z.elim t Fin.val
  let s := fun z : Option (Bool × Fin t) => z.elim (Sum.inl none : Option (Fin t) ⊕ ℕ)
    (fun j => if j.1 then .inr j.2.val else .inl (some j.2))
  have ne : ∀ i, a i ≠ b i := by rintro (_|⟨_,i⟩) <;> simp [a,b,none_elim_eq,some_elim_eq]
  refine ⟨a,b,ne,by simp; omega,in_format ne ⟨r,s,?_,?_⟩⟩
  · rintro (_|⟨_|_,i⟩) (_|⟨_|_,j⟩) <;> simp [s,none_elim_eq,some_elim_eq,Fin.val_inj]
  rintro (_|⟨_|_,i⟩)
  · exact .inl rfl
  · exact .inr (.inl rfl)
  exact .inr (.inr (by simp [a,b,r,s,none_elim_eq,some_elim_eq,min_eq_right i.isLt.le]))

abbrev Vertex (s t : ℕ) := (Fin s ⊕ Fin t) ⊕ (Fin s × Fin t)

/-- Codegrees of a subdivision of a simple complete bipartite graph. -/
theorem no_square {s t : ℕ} {x y z w : Vertex s t} (ne : x ≠ y)
    (a : Complete s t x z) (b : Complete s t y z) (d : Complete s t x w)
    (e : Complete s t y w) : z = w := by
  rcases x with (x|x)|⟨x₁,x₂⟩ <;> rcases y with (y|y)|⟨y₁,y₂⟩ <;>
    rcases z with (z|z)|⟨z₁,z₂⟩ <;> rcases w with (w|w)|⟨w₁,w₂⟩ <;>
    simp [Complete,Sub,Adj] at a b d e ne ⊢ <;> subst_vars <;> simp_all

/-- On every subset, the old palette inequality still holds, even
for the entire range of the new three-by-t examples. -/
theorem old_bound (t : ℕ) (T : Finset (Vertex 3 t)) (D : Finset (Vertex 3 t × Vertex 3 t))
    (ori : Graph.Oriented D)
    (edges : ∀ i j, (i,j) ∈ D → i ∈ T ∧ j ∈ T ∧ Complete 3 t i j) :
    D.card ≤ T.card + T.card / 2 - 1 := by
  let L := T.toLeft.toLeft
  let R := T.toLeft.toRight
  let M := T.toRight
  let P := M.filter fun z => z.1 ∈ L
  let Q := M.filter fun z => z.2 ∈ R
  let dir (x y : Vertex 3 t) := if (x,y) ∈ D then (x,y) else (y,x)
  let left := fun z : Fin 3 × Fin t => dir (.inl (.inl z.1)) (.inr z)
  let right := fun z : Fin 3 × Fin t => dir (.inl (.inr z.2)) (.inr z)
  have bound : D ⊆ P.image left ∪ Q.image right := by
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy,edge⟩ := edges x y h
    have f : dir x y = (x,y) := if_pos h
    have g : dir y x = (x,y) := if_neg (ori _ _ h)
    rcases x with (x|x)|u <;> rcases y with (y|y)|v <;>
      simp [Complete,Sub,Adj] at edge
    · subst x
      exact mem_union_left _ (mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_toRight.mpr hy,
        mem_toLeft.mpr (mem_toLeft.mpr hx)⟩,f⟩)
    · subst x
      exact mem_union_right _ (mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_toRight.mpr hy,
        mem_toRight.mpr (mem_toLeft.mpr hx)⟩,f⟩)
    · subst y
      exact mem_union_left _ (mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_toRight.mpr hx,
        mem_toLeft.mpr (mem_toLeft.mpr hy)⟩,g⟩)
    subst y
    exact mem_union_right _ (mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_toRight.mpr hx,
      mem_toRight.mpr (mem_toLeft.mpr hy)⟩,g⟩)
  have total : L.card + R.card + M.card = T.card := by
    unfold L R M
    rw [card_toLeft_add_card_toRight,card_toLeft_add_card_toRight]
  have cnt : D.card ≤ P.card + Q.card :=
    (card_le_card bound).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
  have p : P.card ≤ M.card := card_le_card (filter_subset _ _)
  have q : Q.card ≤ M.card := card_le_card (filter_subset _ _)
  have q' : Q.card ≤ 3*R.card := by
    have h : Q ⊆ (univ : Finset (Fin 3)) ×ˢ R :=
      fun _ hz => mem_product.mpr ⟨mem_univ _,(mem_filter.mp hz).2⟩
    simpa using card_le_card h
  by_cases l : L.card = 0
  · have h : P.card = 0 := by simp [P,card_eq_zero.mp l]
    by_cases z : R.card = 0
    · have : Q.card = 0 := by omega
      omega
    omega
  omega

end Rainbow.Routes

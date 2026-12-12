import Rainbow.Subdivide

/-! Converse for the unrestricted book format. The colours here are
symbolic. No assertion about prescribed counts enters the converse. -/
namespace Rainbow.Routes
open Finset Book
open scoped Classical
universe u
variable {W E : Type u} {a b : E → W}

theorem pull_slots {Z : Type*} (f : W → Z)
    (s : Slots (f ∘ a) (f ∘ b)) : Slots a b := by
  obtain ⟨r,g,ig,h⟩ := s
  let map := Sum.map f (id : ℕ → ℕ)
  have ex (i : E) : ∃ z : W ⊕ ℕ, map z = g i ∧
      (z = .inl (a i) ∨ z = .inl (b i) ∨ z = .inr (min (r (f (a i))) (r (f (b i))))) := by
    rcases h i with e|e|e
    · exact ⟨.inl (a i),e.symm,.inl rfl⟩
    · exact ⟨.inl (b i),e.symm,.inr (.inl rfl)⟩
    exact ⟨.inr (min (r (f (a i))) (r (f (b i)))),e.symm,.inr (.inr rfl)⟩
  choose p hp using ex
  refine ⟨r ∘ f,p,?_,fun i => (hp i).2⟩
  intro i j eq
  exact ig ((hp i).1.symm.trans ((congrArg map eq).trans (hp j).1))

private theorem separate (ne : ∀ i, a i ≠ b i) (r : W → ℕ) (s : E → W ⊕ ℕ)
    (inj : Function.Injective s) :
    ∃ R : W → ℕ, ∀ i n, s i = .inr n → n = min (r (a i)) (r (b i)) →
    (R (a i) = 3*n ∧ 3*n+1 < R (b i)) ∨ (R (b i) = 3*n ∧ 3*n+1 < R (a i)) := by
  let win (i : E) := if r (a i) ≤ r (b i) then a i else b i
  let H (x : W) := ∃ i, s i = .inr (r x) ∧ win i = x
  let R (x : W) := 3*r x + if H x then 0 else 2
  refine ⟨R,fun i n pay nd => ?_⟩
  have first (x : W) (e : win i = x) (h : r x = n) : R x = 3*n := by
    have u : H x := ⟨i,by rw [h,pay],e⟩
    simp [R,u,h]
  have last (x : W) (e : win i ≠ x) (h : n ≤ r x) : 3*n+1 < R x := by
    unfold R
    split
    next u =>
      obtain ⟨j,hj,eq⟩ := u
      have neq : n ≠ r x := fun m => e ((inj (pay.trans ((congrArg Sum.inr m).trans hj.symm))) ▸ eq)
      omega
    omega
  by_cases h : r (a i) ≤ r (b i)
  · have w : win i = a i := if_pos h
    rw [min_eq_left h] at nd
    exact .inl ⟨first _ w nd.symm,last _ (w.symm ▸ ne i) (nd ▸ h)⟩
  have w : win i = b i := if_neg h
  rw [min_eq_right (le_of_not_ge h)] at nd
  exact .inr ⟨first _ w nd.symm,last _ (w.symm ▸ (ne i).symm) (by omega)⟩

variable [Fintype W] [Fintype E]

def InFormat (a b : E → W) :=
  ∃ (X Y C : Type u) (_fx : Fintype X) (_fy : Fintype Y) (_ox : LinearOrder X)
    (u : X → ℕ) (v : Y → ℕ) (p : X → C) (d : Y → C) (q : ℕ → C) (f : X → Y → C),
    Format u v p d f ∧ Graph.Copy (paint p v q f) univ (Adj a b)


theorem in_format (ne : ∀ i, a i ≠ b i) (slots : Slots a b) : InFormat a b := by
  classical
  obtain ⟨r,s,inj,h⟩ := slots
  obtain ⟨R,sep⟩ := separate ne r s inj
  letI : LinearOrder E := LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  let u (i : E) := Sum.elim R id (s i)
  let v : W ⊕ E → ℕ := Sum.elim R (fun i => Sum.elim R (fun j => 3*j+1) (s i))
  let p (i : E) := (true,s i)
  let d : W ⊕ E → Bool × (W ⊕ ℕ) := Sum.elim (fun x => (false,.inl x)) p
  let q (i : ℕ) : Bool × (W ⊕ ℕ) := (decide (i%3 = 1),.inr (i/3))
  let f : E → W ⊕ E → Bool × (W ⊕ ℕ) := fun i => Sum.elim
    (fun x => if s i = .inl x then d (.inl x) else p i) (fun _ => p i)
  refine ⟨E,W ⊕ E,Bool × (W ⊕ ℕ),inferInstance,inferInstance,inferInstance,u,v,p,d,q,f,?_,?_⟩
  · rintro i (x|j)
    · by_cases e : s i = .inl x
      · exact .inr ⟨by simp [u,e,v],by simp [f,e]⟩
      exact .inl (by simp [f,e])
    exact .inl rfl
  let c := paint p v q f
  let l (x : W) : E ⊕ (W ⊕ E) := .inr (.inl x)
  let g (i : E) : E ⊕ (W ⊕ E) := Sum.elim (fun _ => .inl i) (fun _ => .inr (.inr i)) (s i)
  have shades (i : E) :
      (c (l (a i)) (g i) = (false,s i) ∧ c (l (b i)) (g i) = (true,s i)) ∨
      (c (l (b i)) (g i) = (false,s i) ∧ c (l (a i)) (g i) = (true,s i)) := by
    rcases h i with e|e|e
    · left; simp [c,paint,l,g,f,p,d,e,ne i]
    · right; simp [c,paint,l,g,f,p,d,e,(ne i).symm]
    let n := min (r (a i)) (r (b i))
    have x (z : W) : c (l z) (g i) = q (min (R z) (3*n+1)) := by
      simp [c,paint,l,g,v,e,n]
    have w : q (3*n) = (false,s i) := by
      rw [e]
      change q (3*n) = (false,Sum.inr n)
      simp [q,show 3*n%3 ≠ 1 by omega,show 3*n/3=n by omega]
    have z : q (3*n+1) = (true,s i) := by
      rw [e]
      change q (3*n+1) = (true,Sum.inr n)
      simp [q,show (3*n+1)%3 = 1 by omega,show (3*n+1)/3=n by omega]
    rcases sep i n e rfl with ⟨lo,hi⟩|⟨lo,hi⟩
    · left; rw [x,x,lo,min_eq_left (Nat.le_succ _),min_eq_right hi.le]; exact ⟨w,z⟩
    right; rw [x,x,lo,min_eq_left (Nat.le_succ _),min_eq_right hi.le]; exact ⟨w,z⟩
  have second (i : E) (x : W) (e : End a b i x) : (c (l x) (g i)).2 = s i := by
    rcases shades i with ⟨z,w⟩|⟨z,w⟩ <;> rcases e with rfl|rfl <;> simp [z,w]
  have dis (i : E) : c (l (a i)) (g i) ≠ c (l (b i)) (g i) := by
    rcases shades i with ⟨z,w⟩|⟨z,w⟩ <;> simp [z,w]
  refine realize_copy (f := l) (g := g) (paint_sym p v q f)
    (fun _ _ e => Sum.inl.inj (Sum.inr.inj e)) ⟨?_,?_,?_⟩
  · intro i _ x
    unfold g l
    cases s i <;> simp
  · intro i _ j _ eq
    cases hi : s i <;> cases hj : s j <;> simp [g,hi,hj] at eq <;> exact eq
  intro i _ j _ x y hx hy eq
  have ij := inj ((second i x hx).symm.trans ((congrArg Prod.snd eq).trans (second j y hy)))
  subst j
  refine ⟨rfl,?_⟩
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · rfl
  · exact (dis i eq).elim
  · exact (dis i eq.symm).elim
  rfl

theorem exact_format (ne : ∀ i, a i ≠ b i) : InFormat a b ↔ Slots a b := by
  constructor
  · rintro ⟨X,Y,C,fx,fy,ord,u,v,p,d,q,f,h,copy⟩
    letI := fx
    letI := fy
    letI := ord
    have law := indexed_paint h q id q (fun _ _ => rfl)
    exact pull_slots Sum.inl (routing law copy (subdivided_paths ne))
  exact in_format ne

end Rainbow.Routes

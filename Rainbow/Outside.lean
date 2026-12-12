import Rainbow.Moment
import Rainbow.Tips

/-! Short colour lists are required only off an exceptional relation. -/
set_option linter.unusedSectionVars false
open Finset
noncomputable section
namespace Rainbow.Routes
open Book
variable {V C : Type*} [DecidableEq V] [DecidableEq C] {c : V → V → C}
  {S T W X Y : Finset V} {B : Finset C} {b A q m n s t a : ℕ} {x y v w z : V}
  {R : V → V → Prop} {r : V → C}
open scoped Classical

structure Outside (c : V → V → C) (S : Finset V) (q : ℕ) (R : V → V → Prop) where
  L : V → V → Finset C
  size : ∀ x ∈ S, ∀ y ∈ S, (L x y).card ≤ q
  hit : ∀ x ∈ S, ∀ y ∈ S, ¬ R x y → ∀ z ∈ S, x ≠ z → y ≠ z →
    c x z = c y z ∨ c x z ∈ L x y ∨ c y z ∈ L x y

lemma light_at (sym : ∀ x y, c x y = c y x) (P : Outside c S q R) (sub : T ⊆ S)
    (hx : x ∈ T) (good : ∀ y ∈ T, ¬ R x y)
    (light : ∀ x ∈ T, ∀ i, (nbr c T {i} x).card ≤ s) :
    T.card ≤ 2+(2*q+1)*s := by
  have step (y : V) (hy : y ∈ T) :
      T.card ≤ 2+2*q*s + count T (fun z => y ≠ z ∧ c x z = c y z) := by
    let F := P.L x y
    have a : (nbr c T F x).card ≤ q*s := (row_palette fun i _ =>
      light x hx i).trans (Nat.mul_le_mul_right _ (P.size x (sub hx) y (sub hy)))
    have b' : (nbr c T F y).card ≤ q*s := (row_palette fun i _ =>
      light y hy i).trans (Nat.mul_le_mul_right _ (P.size x (sub hx) y (sub hy)))
    apply le_trans _ (Nat.add_le_add_right (show
        (({x,y} : Finset V) ∪ (nbr c T F x ∪ nbr c T F y)).card ≤ 2+2*q*s from
      (card_union_le _ _).trans (by
        have := card_union_le (nbr c T F x) (nbr c T F y)
        have := card_insert_le x ({y} : Finset V)
        rw [card_singleton] at this
        linarith)) _)
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro z hz
    simp only [mem_union,mem_sel]
    have goal : z ∈ ({x,y} : Finset V) ∪ (nbr c T F x ∪ nbr c T F y) ∨ (y ≠ z ∧ c x z = c y z) := by
      by_cases xz : x = z
      · exact .inl (by simp [xz])
      by_cases yz : y = z
      · exact .inl (by simp [yz])
      rcases P.hit x (sub hx) y (sub hy) (good y hy) z (sub hz) xz yz with e|e|e
      · exact .inr ⟨yz,e⟩
      · exact .inl (mem_union_right _ (mem_union_left _ (mem_nbr.mpr ⟨hz,xz,e⟩)))
      · exact .inl (mem_union_right _ (mem_union_right _ (mem_nbr.mpr ⟨hz,yz,e⟩)))
    simpa only [mem_union,hz,true_and] using goal
  have u := below T _ step
  rw [sum_add_distrib,sum_const,smul_eq_mul,count_same sym] at u
  have t' := times T s fun z hz => light z hz (c x z)
  apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr (show T.Nonempty from ⟨x,hx⟩))
  linarith only [u,t']


noncomputable def width (q : ℕ) := 100*(q+1)
noncomputable def reserve (q t : ℕ) := 8+(4*width q)^4*t

lemma few_unlit (sym : ∀ x y, c x y = c y x) (P : Outside c S q R)
    (diag : ∀ x, ¬ R x x) (bad : Narrow R S S 4 t) (sub : T ⊆ S)
    (size : T.card ≤ 2*width q*a) (big : reserve q t ≤ a) :
    4*(T \ Bright c T a).card ≤ width q*a := by
  let U := T \ Bright c T a
  by_cases sm : U.card ≤ a
  · unfold width
    change 4*U.card ≤ _
    linarith only [sm,Nat.zero_le (q*a),Nat.zero_le a]
  have su : U ⊆ T := sdiff_subset
  have heavy' := heavy (R := R) (S := S) (T := T) (t := t)
    (fun I h => bad I (h.trans sub)) size (by unfold reserve at big; omega)
  rw [show 2*(2*width q)=4*width q by ring] at heavy'
  have ex : ∃ x ∈ U, count T (R x) ≤ a := by
    by_contra! h
    have inc : U ⊆ sel S (fun x => a < count T (R x)) :=
      fun x hx => mem_sel.mpr ⟨sub (su hx),h x hx⟩
    have := (card_le_card inc).trans heavy'
    unfold reserve at big
    omega
  obtain ⟨x,hx,thin⟩ := ex
  let Z := U \ sel T (R x)
  have sz : Z ⊆ U := sdiff_subset
  have l := light_at (s := 10*a) sym P ((sz.trans su).trans sub)
    (show x ∈ Z from mem_sdiff.mpr ⟨hx,fun h => diag x (mem_sel.mp h).2⟩)
    (fun y hy r' => (mem_sdiff.mp hy).2 (mem_sel.mpr ⟨su (sz hy),r'⟩)) (by
      intro y hy i
      apply le_trans (card_le_card (filter_subset_filter _ (sz.trans su)))
      exact le_of_not_gt (fun h => (mem_sdiff.mp (sz hy)).2 (mem_sel.mpr ⟨su (sz hy),i,h⟩)))
  have ge : U.card ≤ Z.card + count T (R x) := card_le_card_sdiff_add_card
  have ha : 8 ≤ a := by unfold reserve at big; omega
  change 4*U.card ≤ _
  unfold width
  linarith only [l,ge,thin,ha,Nat.zero_le (q*a)]

/-- Lists at both ends of an edge cost little in aggregate. -/
theorem restricted_row [Fintype C] (H : Caps c S B b A) (P : Outside c S q R) (hx : x ∈ S) :
    (nbr c S B x).card ≤ count S (R x) + (5*q+4)*b := by
  let U := nbr c S B x \ sel S (R x)
  suffices bd : U.card ≤ (5*q+4)*b by
    have le : (nbr c S B x).card ≤ U.card + count S (R x) := card_le_card_sdiff_add_card
    omega
  have hu' : U ⊆ nbr c S B x := sdiff_subset
  have hU : U ⊆ S := hu'.trans (filter_subset _ _)
  let D := P.L x
  have short (y : V) (hy : y ∈ U) : (D y).card ≤ q := P.size x hx y (hU hy)
  let f (y z : V) := y ≠ z ∧ c y z ∈ (univ : Finset C) ∧ c y z ∈ D y ∧ c y z ∈ D z
  let g (y z : V) := y = z ∨ z ∈ nbr c S (D y ∩ B) x ∨ z ∈ nbr c S {c x y} y
  have gc (y : V) (hy : y ∈ U) : count U (g y) ≤ (q+1)*b+1 := by
    have lim := degree_bound H.sym (hU hy) (H.small _ (mem_nbr.mp (hu' hy)).2.2)
    have low : (nbr c S (D y ∩ B) x).card ≤ q*b :=
      (row_palette fun i hi => degree_bound H.sym hx (H.small _ (mem_inter.mp hi).2)).trans
        (Nat.mul_le_mul_right _ ((card_le_card inter_subset_left).trans (short y hy)))
    have sub : sel U (g y) ⊆ insert y (nbr c S (D y ∩ B) x ∪ nbr c S {c x y} y) := by
      intro z hz
      obtain ⟨_,h⟩ := mem_sel.mp hz
      exact mem_insert.mpr (h.imp Eq.symm mem_union.mpr)
    exact (card_le_card sub).trans ((card_insert_le _ _).trans
      (by have := (card_union_le _ _).trans (Nat.add_le_add low lim)
          rw [Nat.add_mul,one_mul]; omega))
  have one (y : V) (hy : y ∈ U) (z : V) (hz : z ∈ U) (a : ¬g y z) (d : ¬g z y) :
      c y z ∈ D y := by
    obtain ⟨sz,xz,col⟩ := mem_nbr.mp (hu' hz)
    have yz : y ≠ z := fun e => a (.inl e)
    rcases P.hit x hx y (hU hy) (fun h => (mem_sdiff.mp hy).2 (mem_sel.mpr ⟨hU hy,h⟩)) z sz xz yz with e|e|e
    · exact (d (.inr (.inr (mem_nbr.mpr ⟨hU hy,yz.symm,
        mem_singleton.mpr ((H.sym z y).trans e.symm)⟩)))).elim
    · exact (a (.inr (.inl (mem_nbr.mpr ⟨sz,xz,mem_inter.mpr ⟨e,col⟩⟩)))).elim
    · exact e
  have step (y : V) (hy : y ∈ U) :
      U.card ≤ count U (f y) + (count U (g y) + count U (fun z => g z y)) := by
    apply le_trans _ (Nat.add_le_add_left (card_union_le _ _) _)
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro z hz
    by_cases a : g y z
    · exact mem_union_right _ (mem_union_left _ (mem_sel.mpr ⟨hz,a⟩))
    by_cases d : g z y
    · exact mem_union_right _ (mem_union_right _ (mem_sel.mpr ⟨hz,d⟩))
    exact mem_union_left _ (mem_sel.mpr ⟨hz,fun e => a (.inl e),mem_univ _,
      one y hy z hz a d, (H.sym y z).symm ▸ one z hz y hy d a⟩)
  have ff : (∑ y ∈ U, count U (f y)) ≤ 3*U.card*q*b :=
    both hU D (fun i _ => H.all i) short (by rw [← sq]; exact H.sq)
  have gg := times U _ gc
  have u := below U _ step
  rw [sum_add_distrib,sum_add_distrib,← swap_count U U g] at u
  change U.card ≤ _
  by_cases hu : U.card = 0
  · simp [hu]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hu)
  linarith only [u,ff,gg,Nat.mul_le_mul_left U.card H.pos]
noncomputable def lists (P : Outside c S q R) (T : Finset V) (a : ℕ) (x : V) :=
  popular T (P.L x) a

lemma short_lists (P : Outside c S q R) (sub : T ⊆ S) (hx : x ∈ S) (hT : T.card ≤ m*a)
    (pa : 0 < a) : (lists P T a x).card ≤ m*q := by
  have e := pop_bound T (P.L x) a (fun y hy => P.size x hx y (sub hy))
  unfold lists
  apply Nat.le_of_mul_le_mul_right _ pa
  linarith only [e,Nat.mul_le_mul_right q hT,Nat.zero_le (popular T (P.L x) a).card]

/-- Tips outside a column list can only be supported by a few star colours
on each spine. The column vertex may be outside T. -/
lemma unlisted (H : Caps c S B b A) (P : Outside c S q R)
    (sub : T ⊆ S) (sw : W ⊆ S) (hx : x ∈ S)
    (large : ∀ v ∈ W, Star c T a v (r v))
    (pa : 0 < a) (ha : A ≤ a*s)
    (ok : count T (R x) ≤ a)
    (rare : ∀ v ∈ W, x ≠ v ∧ c x v ≠ r v ∧ c x v ∉ lists P T a x) :
    W.card*(6*a) ≤ T.card*(q*s) := by
  have step (v : V) (hv : v ∈ W) : 6*a ≤ count T (fun z => r v ∈ P.L x z) := by
    obtain ⟨vx,ne,no⟩ := rare v hv
    have few : count T (fun z => c x v ∈ P.L x z) ≤ a :=
      le_of_not_gt (mt mem_pop.mpr no)
    let U := nbr c T {r v} v
    have h : U ⊆ sel T (R x) ∪ (sel T (fun z => c x v ∈ P.L x z) ∪
        sel T (fun z => r v ∈ P.L x z)) := by
      intro z hz
      obtain ⟨tz,vz,eq⟩ := mem_nbr.mp hz
      have e := (H.sym z v).trans (mem_singleton.mp eq)
      by_cases h : R x z
      · exact mem_union_left _ (mem_sel.mpr ⟨tz,h⟩)
      apply mem_union_right
      have g := P.hit x hx z (sub tz) h v (sw hv) vx vz.symm
      rw [e] at g
      exact (mem_union.mpr
        ((g.resolve_left ne).imp (fun u => mem_sel.mpr ⟨tz,u⟩) (fun u => mem_sel.mpr ⟨tz,u⟩)))
    have h' : U.card ≤ count T (R x) + (count T (fun z => c x v ∈ P.L x z) +
        count T (fun z => r v ∈ P.L x z)) :=
      (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
    have big : 10*a < U.card := large v hv
    omega
  apply le_trans (below W _ step)
  rw [swap_count W T (fun v z => r v ∈ P.L x z)]
  apply times
  intro z hz
  apply le_trans _ (Nat.mul_le_mul_right s (P.size x hx z (sub hz)))
  apply by_label W (P.L x z) _ r _ (fun _ _ u => u)
  intro i _
  exact (smaller (fun _ _ u => u.2)).trans (star_fiber H sub sw large pa ha i)

end Rainbow.Routes

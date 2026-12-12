import Rainbow.SparseBound
import Rainbow.FanBudget
import Rainbow.Simultaneous

/-! A single prescribed vector forces a rich complete bipartite graph. -/
namespace Rainbow.Routes
open Finset Book Filter
open scoped Classical
variable {V C : Type*} {c : V → V → C} {x y : V} {d : ℕ}

def Rich (c : V → V → C) (d : ℕ) (x y : V) :=
  ∀ F : Finset C, F.card ≤ d → ∃ z, x ≠ z ∧ y ≠ z ∧
    c x z ≠ c y z ∧ c x z ∉ F ∧ c y z ∉ F

theorem flip (h : Rich c d x y) : Rich c d y x := by
  intro F hF
  obtain ⟨z,xz,yz,dif,s,t⟩ := h F hF
  exact ⟨z,yz,xz,dif.symm,t,s⟩

theorem distinct (h : Rich c d x y) : x ≠ y := by
  rintro rfl
  obtain ⟨_,_,_,dif,_⟩ := h ∅ (by simp)
  exact dif rfl

theorem off_rich (c : V → V → C) (S : Finset V) (d : ℕ) :
    Nonempty (Outside c S d (Rich c d)) := by
  have pick (x y : V) : ∃ F : Finset C, F.card ≤ d ∧
      (¬ Rich c d x y → ∀ z, x ≠ z → y ≠ z → c x z = c y z ∨
        c x z ∈ F ∨ c y z ∈ F) := by
    by_cases h : Rich c d x y
    · exact ⟨∅,by simp,fun bad => (bad h).elim⟩
    unfold Rich at h
    push_neg at h
    obtain ⟨F,hF,deny⟩ := h
    refine ⟨F,hF,fun _ z xz yz => ?_⟩
    by_contra! e
    exact e.2.2 (deny z xz yz e.1 e.2.1)
  choose L h using pick
  exact ⟨L,fun x _ y _ => (h x y).1,fun x _ y _ no z _ => (h x y).2 no z⟩

def Grid (c : V → V → C) (S : Finset V) (d t : ℕ) :=
  ∃ I ⊆ S, I.card = 4 ∧ ∃ J ⊆ S, J.card = t ∧ Disjoint I J ∧
    ∀ i ∈ I, ∀ j ∈ J, Rich c d i j

theorem force_grid [DecidableEq V] [DecidableEq C] [Fintype C]
    {S : Finset V} {B : Finset C} {b A t : ℕ} (H : Caps c S B b A)
    (cap : S.card ≤ A) (size : A*S.card ≤ b^3) (room : S.card^3 ≤ b^4)
    (big : reserve d t ≤ b) (excess : coeff d t*b^2 < mass c S B) :
    Grid c S d t := by
  by_contra no
  have bad : Narrow (Rich c d) S S 4 t := by
    intro I sub hI
    by_contra! many
    obtain ⟨J,sj,hj⟩ := exists_subset_card_eq many.le
    refine no ⟨I,sub,hI,J,fun _ h => (mem_sel.mp (sj h)).1,hj,?_,?_⟩
    · exact disjoint_left.mpr fun x u v => distinct ((mem_sel.mp (sj v)).2 x u) rfl
    exact fun i hi j h => flip ((mem_sel.mp (sj h)).2 i hi)
  have rev : Narrow (fun y x => Rich c d x y) S S 4 t :=
    fun I h z => (smaller fun _ _ r i hi => flip (r i hi)).trans (bad I h z)
  obtain ⟨P⟩ := off_rich c S d
  exact not_le_of_gt excess (sparse_bound H P (fun _ h => distinct h rfl)
    bad rev big cap size room)

theorem grid_budget (d t : ℕ) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop,
    let n := ⌊cubeScale k / L⌋₊
    ∃ w : Fin k → ℕ, (∑ i, w i) = n.choose 2 ∧
      (∃ c : Fin n → Fin n → Fin k, Matches w c) ∧
      ∀ c : Fin n → Fin n → Fin k, Matches w c → Grid c univ d t := by
  obtain ⟨L,hL,h⟩ := scale_budget (reserve d t) (coeff d t) (by unfold coeff; omega)
  refine ⟨L,hL,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with k h hk
  obtain ⟨_,b,A,w,B,ws,bp,ba,wa,wb,size,cap,room,big,large⟩ := h
  refine ⟨w,ws,any_budget hk w ws,?_⟩
  rintro c ⟨sc,hw⟩
  have H : Caps c univ B b A :=
    ⟨sc,bp,ba,fun i => (hw i).le.trans (Nat.mul_le_mul_left _ (wa i)),
      fun i hi => (hw i).le.trans (Nat.mul_le_mul_left _ (wb i hi))⟩
  refine force_grid H (by simpa using cap) (by simpa using size)
    (by simpa using room) big ?_
  have hm : mass c univ B = 2 * ∑ i ∈ B, w i := by
    rw [mass_sum, mul_sum]
    exact sum_congr rfl fun i _ => hw i
  rw [hm]
  omega
end Rainbow.Routes

import Rainbow.Spines
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! A rectangular moment bound with distinct neighbours. -/
namespace Rainbow.Routes
open Finset Book
open scoped Classical
variable {V W : Type*} {S : Finset V} {T : Finset W}
    {p t a m b : ℕ} {R : V → W → Prop}

def Narrow (R : V → W → Prop) (S : Finset V) (T : Finset W) (p t : ℕ) :=
  ∀ I ⊆ T, I.card = p → count S (fun x => ∀ y ∈ I, R x y) ≤ t

theorem moment (bad : Narrow R S T p t) :
    ∑ x ∈ S, (count T (R x) - p)^p ≤ T.card^p*t := by
  induction p generalizing S T with
  | zero =>
    have h := bad ∅ (empty_subset _) rfl
    simpa [count,sel] using h
  | succ p ih =>
    let F (x : V) (y : W) := if R x y then (count (T.erase y) (R x) - p)^p else 0
    have row (x : V) : (count T (R x) - (p+1))^(p+1) ≤ ∑ y ∈ T, F x y := by
      have h : (count T (R x) - (p+1))^(p+1) ≤
          ∑ _ ∈ sel T (R x), (count T (R x) - (p+1))^p := by
        rw [sum_const, smul_eq_mul, pow_succ']
        exact Nat.mul_le_mul_right _ (Nat.sub_le ..)
      apply h.trans
      unfold sel
      rw [sum_filter]
      refine sum_le_sum fun y _ => ?_
      unfold F
      split
      · apply Nat.pow_le_pow_left
        have hs : sel T (R x) ⊆ insert y (sel (T.erase y) (R x)) := by
          intro z hz
          obtain ⟨hz,u⟩ := mem_sel.mp hz
          by_cases e : z = y
          · exact mem_insert.mpr (.inl e)
          exact mem_insert_of_mem (mem_sel.mpr ⟨mem_erase.mpr ⟨e,hz⟩,u⟩)
        have := (card_le_card hs).trans (card_insert_le _ _)
        unfold count
        omega
      · exact le_rfl
    have col (y : W) (hy : y ∈ T) : ∑ x ∈ S, F x y ≤ T.card^p*t := by
      have h : Narrow R (sel S (fun x => R x y)) (T.erase y) p t := by
        intro I hi he
        have no : y ∉ I := fun e => (mem_erase.mp (hi e)).1 rfl
        apply le_trans _ (bad (insert y I) (insert_subset hy (hi.trans (erase_subset ..)))
          (by rw [card_insert_of_not_mem no,he]))
        apply card_le_card
        intro x hx
        obtain ⟨s,u⟩ := mem_sel.mp hx
        obtain ⟨m',r⟩ := mem_sel.mp s
        refine mem_sel.mpr ⟨m',fun z hz => ?_⟩
        rcases mem_insert.mp hz with rfl|hz
        · exact r
        exact u z hz
      have e := ih h
      unfold sel at e
      rw [sum_filter] at e
      exact e.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (card_le_card (erase_subset ..)) _))
    apply (sum_le_sum fun x _ => row x).trans
    rw [sum_comm,pow_succ',mul_assoc]
    exact times _ _ col

theorem heavy (bad : Narrow R S T 4 t) (size : T.card ≤ m*a) (ha : 8 ≤ a) :
    count S (fun x => a < count T (R x)) ≤ (2*m)^4*t := by
  let U := sel S (fun x => a < count T (R x))
  have st (x : V) (hx : x ∈ U) : a^4 ≤ 2^4 * (count T (R x)-4)^4 := by
    rw [← mul_pow]
    have h := (mem_sel.mp hx).2
    exact Nat.pow_le_pow_left (by omega) _
  have u := below U _ st
  rw [← mul_sum] at u
  apply Nat.le_of_mul_le_mul_right _ (show 0 < a^4 by positivity)
  apply u.trans
  have sub : U ⊆ S := fun _ h => (mem_sel.mp h).1
  calc
    _ ≤ 2^4 * (T.card^4*t) := Nat.mul_le_mul_left _ ((sum_le_sum_of_subset sub).trans (moment bad))
    _ ≤ 2^4 * ((m*a)^4*t) := by gcongr
    _ = _ := by ring

private lemma cauchy (D : Finset V) (f : V → ℕ) :
    (∑ x ∈ D, f x)^2 ≤ D.card * ∑ x ∈ D, f x ^ 2 := by
  simpa using sum_mul_sq_le_sq_mul_sq D (fun _ => 1) f

theorem rectangle (bad : Narrow R S T 4 t) (room : S.card^3 ≤ b^4) (small : T.card ≤ m*b) :
    ∑ x ∈ S, count T (R x) ≤ (4 + m*(t+1))*b^2 := by
  let f (x : V) := count T (R x) - 4
  have e : (∑ x ∈ S, f x)^4 ≤ S.card^3*(T.card^4*t) := by
    have z := cauchy S (fun x => f x ^ 2)
    simp only [← pow_mul,show 2*2=4 by decide] at z
    calc
      _ = ((∑ x ∈ S, f x)^2)^2 := by ring
      _ ≤ (S.card * ∑ x ∈ S, f x ^ 2)^2 := Nat.pow_le_pow_left (cauchy _ _) _
      _ = S.card^2*(∑ x ∈ S, f x ^ 2)^2 := mul_pow ..
      _ ≤ S.card^2*(S.card*(T.card^4*t)) :=
        Nat.mul_le_mul_left _ (z.trans (Nat.mul_le_mul_left _ (moment bad)))
      _ = _ := by ring
  have bound : ∑ x ∈ S, f x ≤ m*(t+1)*b^2 := by
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (Nat.zero_le _)
    apply e.trans
    calc
      _ ≤ b^4*((m*b)^4*(t+1)^4) := Nat.mul_le_mul room
        (Nat.mul_le_mul (Nat.pow_le_pow_left small _) ((Nat.le_succ _).trans
          (Nat.le_self_pow (by decide : 4 ≠ 0) _)))
      _ = _ := by ring
  have n : S.card ≤ b^2 := by
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (Nat.zero_le _)
    rw [← pow_mul]
    by_cases hb : b = 0
    · simpa [hb] using room
    exact room.trans (pow_le_pow_right₀ (by omega) (by decide))
  have s := sum_le_sum (s := S) (fun x _ => show count T (R x) ≤ 4 + f x from by unfold f; omega)
  rw [sum_add_distrib,sum_const,smul_eq_mul] at s
  linarith only [n,bound,s]
end Rainbow.Routes

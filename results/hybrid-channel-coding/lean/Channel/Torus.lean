import Channel.Annulus

/-! A product of circles thickened by one interval, embedded in a cube
of the same dimension. The inverse conclusion is coordinatewise modulo
integers, and uses the ordinary distance on the last coordinate. -/
namespace Channel.Roll
open Presentation.Mesh
noncomputable section

def embed : (m : ℕ) → Vec m → ℝ → Vec (m+1)
  | 0, _, z => fun _ => z
  | m+1, x, z =>
    Fin.cons (coord (x 0) z) (embed m (fun i => x i.succ) (coord (x 0+1/4) z))

variable {m : ℕ} {x y : Vec m} {t z w : ℝ}

lemma chart (x : Vec m) (u : 0 ≤ z ∧ z ≤ 1) : Cube (embed m x z) := by
  induction m generalizing z with
  | zero => intro i; exact u
  | succ m ih =>
    intro i
    cases i using Fin.cases with
    | zero => simpa only [embed,Fin.cons_zero] using coord_range (x 0) u
    | succ i =>
      simpa only [embed,Fin.cons_succ] using
        ih (fun i => x i.succ) (coord_range (x 0+1/4) u) i

lemma embed_lip (u : 0 ≤ z ∧ z ≤ 1) (v : ∀ i, |x i-y i| ≤ t) (b : |z-w| ≤ 3*t) :
    ∀ i, |embed m x z i-embed m y w i| ≤ 3*t := by
  induction m generalizing z w with
  | zero => intro i; exact b
  | succ m ih =>
    intro i
    cases i using Fin.cases with
    | zero => simpa only [embed,Fin.cons_zero] using coord_lip u (v 0) b
    | succ i =>
      have d : |x 0+1/4-(y 0+1/4)| ≤ t := by rw [add_sub_add_right_eq_sub]; exact v 0
      simpa only [embed,Fin.cons_succ] using
        ih (x:=fun j => x j.succ) (y:=fun j => y j.succ) (coord_range (x 0+1/4) u)
          (fun j => v j.succ) (coord_lip u d b) i

theorem lift_angles (d : 0 ≤ t) (u : 0 ≤ z ∧ z ≤ 1) (v : 0 ≤ w ∧ w ≤ 1)
    (e : ∀ i, |embed m x z i-embed m y w i| ≤ t) :
    |z-w| ≤ 8^m*t ∧ ∀ i, Arc (8^m*t) (x i) (y i) := by
  induction m generalizing z w with
  | zero =>
    exact ⟨by simpa only [embed,pow_zero,one_mul] using e 0, fun i => Fin.elim0 i⟩
  | succ m ih =>
    have g := ih (x:=fun j => x j.succ) (y:=fun j => y j.succ)
      (coord_range (x 0+1/4) u) (coord_range (y 0+1/4) v)
      (fun i => by simpa only [embed,Fin.cons_succ] using e i.succ)
    have h : |coord (x 0) z-coord (y 0) w| ≤ t := by
      simpa only [embed,Fin.cons_zero] using e 0
    have a : t ≤ 8^m*t := le_mul_of_one_le_left d (one_le_pow₀ (by norm_num))
    have f := inverse u.1 v.1 (h.trans a) g.1
    rw [pow_succ',mul_assoc]
    refine ⟨f.1,?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact f.2
    | succ i => exact (g.2 i).weaken (le_mul_of_one_le_left (d.trans a) (by norm_num))

def wrap (x : Vec (m+1)) : Vec (m+1) :=
  embed m (fun i => x i.castSucc) (x (Fin.last m))

variable {a b : Vec (m+1)}

lemma wrap_range (u : 0 ≤ a (Fin.last m) ∧ a (Fin.last m) ≤ 1) :
    Cube (wrap a) := chart _ u

lemma wrap_lip (d : 0 ≤ t) (u : 0 ≤ a (Fin.last m) ∧ a (Fin.last m) ≤ 1)
    (v : ∀ i, |a i-b i| ≤ t) :
    ∀ i, |wrap a i-wrap b i| ≤ 3*t :=
  embed_lip u (fun i => v i.castSucc) ((v _).trans (by linarith))

theorem recover (d : 0 ≤ t) (u : 0 ≤ a (Fin.last m) ∧ a (Fin.last m) ≤ 1)
    (v : 0 ≤ b (Fin.last m) ∧ b (Fin.last m) ≤ 1)
    (e : ∀ i, |wrap a i-wrap b i| ≤ t) :
    ∀ i, Arc (8^m*t) (a i) (b i) := by
  have g := lift_angles (x:=fun i => a i.castSucc) (y:=fun i => b i.castSucc) d u v e
  intro i
  cases i using Fin.lastCases with
  | last => exact ⟨0,by simpa using g.1⟩
  | cast i => exact g.2 i

end
end Channel.Roll

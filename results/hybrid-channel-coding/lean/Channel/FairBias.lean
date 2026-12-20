import Channel.FairMachine
import Channel.EqualAxes

/-! Taking a remainder without budgeting for its bias can violate the
pointwise risk. The counterexample has one message and a fixed decoder. -/
namespace Channel.Bias
open MeasureTheory Presentation.Mesh Finset Domain Arithmetic
open scoped Classical
noncomputable section

def base (t : Fin 6) : X 1 :=
  ⟨fun _ => if t.val < 3 then 1 else 0,fun _ => by split <;> norm_num⟩

def top : X 1 := ⟨fun _ => 3/4,fun _ => by norm_num⟩
def bottom : X 1 := ⟨fun _ => 1/4,fun _ => by norm_num⟩
def zero : X 1 := ⟨0,fun _ => by simp⟩

def read (z : Fin 1 × Vec 1) := if (1:ℝ)/2 ≤ z.2 0 then top else bottom

lemma table : Measurable read :=
  Measurable.ite (measurableSet_le measurable_const ((measurable_pi_apply 0).comp measurable_snd))
    measurable_const measurable_const

def code (t : Fin 6) : Code 1 1 1 1 where
  signal _ := base t
  speed := by intro x y; rw [dist_self,one_mul]; exact dist_nonneg
  message _ := 0
  decoder := read
  tag := measurable_const
  table := table

lemma wired : Coupled code :=
  ⟨(measurable_of_countable base).comp measurable_fst,measurable_const,table.comp measurable_snd⟩

lemma reading (t : Fin 6) (w : Vec 1) (v : ‖w‖ ≤ 3/8) :
    read (0,(base t).val+w) = if t.val < 3 then top else bottom := by
  have g : |w 0| ≤ 3/8 := (Real.norm_eq_abs _).ge.trans ((norm_le_pi_norm w 0).trans v)
  obtain ⟨a,b⟩ := abs_le.mp g
  simp only [read,base,Pi.add_apply]
  by_cases q : t.val < 3
  · simp only [if_pos q,if_pos (show (1:ℝ)/2 ≤ 1+w 0 by linarith)]
  simp only [if_neg q,if_neg (show ¬(1:ℝ)/2 ≤ 0+w 0 by linarith)]

lemma succeeds (t : Fin 6) (x : X 1)
    (q : if t.val < 3 then 1/2 ≤ x.val 0 else x.val 0 ≤ 1/2) :
    Good (code t) (1/4) (3/8) x := by
  intro w v
  change ‖(read (0,(base t).val+w)).val-x.val‖ ≤ 1/4
  rw [reading t w v,← dist_eq_norm,dist_pi_le_iff (by norm_num)]
  intro i
  rw [Subsingleton.elim i (0 : Fin 1),Real.dist_eq]
  have z := x.property 0
  split_ifs at q ⊢ <;> simp only [top,bottom,abs_le] <;> constructor <;> linarith

lemma zero_iff (t : Fin 6) :
    ¬Good (code t) (1/4) (3/8) zero ↔ t.val < 3 := by
  constructor
  · exact fun g => by_contra (fun e => g (succeeds t zero (by simp [e,zero])))
  intro y u
  have h := u 0 (by norm_num)
  change ‖(read (0,(base t).val+0)).val-zero.val‖ ≤ 1/4 at h
  rw [reading t 0 (by norm_num),if_pos y,← dist_eq_norm,dist_pi_le_iff (by norm_num)] at h
  have w := h 0
  norm_num [Real.dist_eq,zero,top] at w

lemma weight {P : ℕ} (a : Fin P → Prop) [DecidablePred a] :
    (coins P).real {i | a i} = (univ.filter a).card / (P:ℝ) := by
  rw [coins_real]
  congr!

lemma uniform : Pointwise code (coins 6) (1/4) (3/8) (1/2) := by
  haveI := coins_prob (show 0 < 6 by decide)
  intro x
  rcases le_total (x.val 0) (1/2) with t|t
  · refine (measureReal_mono (show {i | ¬Good (code i) (1/4) (3/8) x} ⊆
      {i : Fin 6 | i.val < 3} from fun i h => by_contra (fun e =>
      h (succeeds i x (by rw [if_neg (show ¬i.val < 3 from e)]; exact t))))).trans ?_
    rw [weight,show (univ.filter fun i : Fin 6 => i.val < 3).card = 3 by decide]
    norm_num
  refine (measureReal_mono (show {i | ¬Good (code i) (1/4) (3/8) x} ⊆
    {i : Fin 6 | 3 ≤ i.val} from fun i h => le_of_not_gt (fun e =>
    h (succeeds i x (by rw [if_pos e]; exact t))))).trans ?_
  rw [weight,show (univ.filter fun i : Fin 6 => 3 ≤ i.val).card = 3 by decide]
  norm_num

def folded (w : Fin 3 → Fin 2) := code (residue (by decide : 0 < 6) (binaryValue w))

lemma five_eighths :
    (fair 3).real {w | ¬Good (folded w) (1/4) (3/8) zero} = 5/8 := by
  have e : {w | ¬Good (folded w) (1/4) (3/8) zero} =
      binaryValue ⁻¹' {i : Fin (2^3) | i.val%6 < 3} := by
    ext x
    exact zero_iff _
  rw [e,fair_push,weight,show (univ.filter fun i : Fin (2^3) => i.val%6 < 3).card = 5 by decide]
  norm_num

lemma two : Mall 1 1 1 (1/4) (3/8) = 2 := by
  have t : 0 < (1:ℝ)/4 := by norm_num
  have c : Packing.perAxis (1/4) = 2 := by
    rw [Packing.perAxis,Nat.ceil_eq_iff (by decide)]
    norm_num
  have d : Digital.count 1 (1/4) = 2 := by rw [Digital.count,pow_one]; exact c
  have e : Mall 1 1 1 (1/4) (3/8) ≤ 2 :=
    (min_le_code (Digital.all_upper 1 1 (3/8) zero_le_one t)).trans_eq d
  have g : 1 ≤ Mall 1 1 1 (1/4) (3/8) := by
    exact_mod_cast (Mall_attained 1 1 (3/8) le_rfl t (by norm_num)).one
  have b : Mall 1 1 1 (1/4) (3/8) ≠ 1 := by
    intro w
    have q := (Packing.equal Nat.one_pos le_rfl t (by norm_num)
      (by norm_num : (0:ℝ) ≤ 3/8)).1.mp w
    norm_num [Packing.Allows,c] at q
  omega

theorem counterexample :
    Mall 1 1 1 (1/4) (3/8) = 2 ∧ Coupled code ∧ (∀ i j, (code i).decoder = (code j).decoder) ∧
    Pointwise code (coins 6) (1/4) (3/8) (1/2) ∧ Coupled folded ∧
    (fair 3).real {w | ¬Good (folded w) (1/4) (3/8) zero} = 5/8 ∧
    ¬Pointwise folded (fair 3) (1/4) (3/8) (1/2) := by
  refine ⟨two,wired,fun _ _ => rfl,uniform,
    wired.change (f:=fun y => residue (by decide : 0 < 6) (binaryValue (b:=3) y))
      (measurable_of_countable _),five_eighths,fun v => ?_⟩
  have t := v zero
  rw [five_eighths] at t
  norm_num at t

end
end Channel.Bias

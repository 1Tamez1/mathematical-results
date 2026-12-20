import Proof.TensorTail

/-! Exact schedule of the full-order allocation, including the minimum bit
count for these blocks and the rounded interval at its actual cost. -/
namespace BD.Tensor
open Real Presentation.DetRange Matrix Finset Filter

variable {n q j : ℕ}

theorem radix_spec (h : 2 ≤ capacity n) (p : q ∈ radices n) :
    Generated (4*q) ∧ 2 ≤ q ∧ q ≤ first n := by
  rcases List.mem_cons.mp p with rfl|t
  · have c := choice h
    exact ⟨c.2.1,c.2.2.1,le_rfl⟩
  obtain ⟨⟨i,rfl⟩,lo,hi⟩ := tail_member h t
  exact ⟨(show Generated 4 from dyadic 2).mul (dyadic i),lo,hi⟩

/-- This is exactly the least admissible k for the whole list. -/
theorem bits_iff (h : 2 ≤ capacity n) :
    bits n ≤ j ↔ ∀ q ∈ radices n, q ≤ 2^j := by
  rw [bits,Nat.clog_le_iff_le_pow (by decide)]
  exact ⟨fun u q p => (radix_spec h p).2.2.trans u,fun u => u _ List.mem_cons_self⟩

lemma bit_budget (h : 2 ≤ capacity n) : bits n ≤ digitsNeeded n := by
  have b := (choice h).2.2.2.1
  have p := digits_gt n
  unfold capacity at b
  rw [bits,Nat.clog_le_iff_le_pow (by decide)]
  omega

lemma sum_bounds (h : 2 ≤ capacity n) :
    (radices n).sum ≤ capacity n ∧ capacity n ≤ (radices n).sum+1 := by
  obtain ⟨lo,hi,_⟩ := bounds n
  have size := (choice h).2.2.2.1
  unfold rest at lo hi
  rw [radices,List.sum_cons]
  omega

theorem schedule (h : 2 ≤ capacity n) :
    Valid (radices n) (bits n) ∧ (∀ q ∈ radices n, 2 ≤ q) ∧
    cost (radices n) + 3 + 2*bits n ≤ n ∧ Allocated n (volume (radices n)) := by
  obtain ⟨_,g,gt,le,_,best⟩ := choice h
  obtain ⟨_,size,_,e,a⟩ := split_spec gt le g.hadamard
  obtain ⟨_,_,c,v⟩ := bounds n
  refine ⟨?_,fun q p => (radix_spec h p).2.1,?_,first n,rest n,e,best,Nat.add_sub_of_le le,?_⟩
  · intro q p
    have d := radix_spec h p
    exact ⟨d.1.hadamard,lt_of_lt_of_le (by decide) d.2.1,(bits_iff h).mp le_rfl q p⟩
  · change 8*first n-1 + cost (tail n) + 3 + 2*bits n ≤ n
    change 8*first n-1 + cost (chunks (digitsNeeded (rest n)) (rest n)) +
      3 + 2*digitsNeeded n ≤ n at size
    have := bit_budget h
    omega
  have eq : volume (radices n) = volume (first n :: chunks (digitsNeeded (rest n)) (rest n)) :=
    congrArg (fun z => (first n)^(4*first n-2)*z) v
  rw [eq]
  exact a

theorem rounded (h : 32 ≤ n) : 1 ≤ endpoint n ∧ endpoint n ≤ bStar n ∧
    log (endpoint n) ≤ leading n := by
  have a := room h
  obtain ⟨v,_,u,d,r,e,_,_,b⟩ := schedule a
  have p := b.large
  have sz := (sum_bounds a).1
  unfold capacity at sz
  exact ⟨by unfold endpoint; omega,finite_endpoint _ v u,endpoint_upper v (by omega) (by omega) p⟩

theorem witness (h : 32 ≤ n) (hd : q ≤ endpoint n) :
    ∃ (U : Square n) (s j : Fin n), Binary U ∧ U.det = 1 ∧ U⁻¹ j s = (q:ℤ) ∧
      U s = pick s ∧ j ≠ s ∧ Binary (U.updateRow s (pick j)) ∧
      (U.updateRow s (pick j)).det = (q:ℤ) ∧ (U.updateRow s (pick j)).adjugate s s = 1 ∧
      ∑ i ∈ univ.erase j, |U⁻¹ i s| ≤ 6*(q:ℤ)+2^(bits n+1) := by
  obtain ⟨v,p,b,_⟩ := schedule (room h)
  have a := volume_pos _ v
  unfold endpoint at hd
  obtain ⟨U,s,j,c,d,e,t,g,u,w,f,z⟩ := mixed_radix _ v b (D:=q) (by omega)
  exact ⟨U,s,j,c,d,e,t,g,u,w,f,z p⟩

theorem lower {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, leading n - log (endpoint n) ≤ ε*n := by
  have alloc : ∀ᶠ n : ℕ in atTop, Allocated n (volume (radices n)) :=
    (eventually_ge_atTop 32).mono fun _ hn => (schedule (room hn)).2.2.2
  exact allocated_lower alloc hε

theorem loss :
    (fun n : ℕ => leading n - log (endpoint n)) =o[atTop] (fun n => (n:ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [lower hε,eventually_ge_atTop 32] with n b h
  simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (rounded h).2.2),
    Nat.abs_cast] using b

theorem asymptotic (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)/2*log n - (3/2:ℝ)*n*log 2 - ε*n ≤ log (bStar n) := by
  filter_upwards [lower hε,eventually_ge_atTop 32] with n b h
  obtain ⟨p,e,_⟩ := rounded h
  have t := log_le_log (by exact_mod_cast p : 0 < (endpoint n:ℝ))
    (by exact_mod_cast e : (endpoint n:ℝ) ≤ bStar n)
  unfold leading at b
  linarith

end BD.Tensor

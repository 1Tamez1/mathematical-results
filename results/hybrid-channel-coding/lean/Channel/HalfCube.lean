import Channel.MiddlePair

/-! A balanced separator of the cube graph contains at least
the middle binomial coefficient of vertices. Even dimension splits
at the first bit into two odd-dimensional counts. -/
namespace Channel.Harper
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ} {x y z : Vertex n} {A B : Finset (Vertex n)}

def earlyHalf (d : ℕ) := join (n:=2*d+1) 0 (fun _ => low d)

lemma early_count (d : ℕ) : 2*(earlyHalf d).card = 2^(2*d+1+1) := by
  rw [cardinal 0 (earlyHalf d),Fintype.sum_bool,earlyHalf,slab_join,slab_join,
    low_count,pow_succ _ (2*d+1),mul_comm]

lemma first_wt (x : Vertex (n+1)) :
    wt x = (x 0).toNat + wt (cutBit 0 x) := by
  have t := wt_add 0 (x 0) (cutBit 0 x)
  rwa [add_cut] at t

lemma early (d : ℕ) : ∀ x ∈ earlyHalf d, ∀ y ∉ earlyHalf d, Earlier x y := by
  intro x u y v
  have a : wt (cutBit 0 x) ≤ d := (mem_filter.mp (mem_filter.mp u).2).2
  have b : d < wt (cutBit 0 y) :=
    lt_of_not_ge fun w => v (mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,w⟩⟩)
  have f := first_wt x
  have g := first_wt y
  cases t : x 0 <;> cases s : y 0 <;> simp [t,s] at f g
  · exact .inl (by omega)
  · exact .inl (by omega)
  · rcases lt_or_ge (wt x) (wt y) with q|q
    · exact .inl q
    exact .inr ⟨by omega,0,t,s,fun i h => False.elim ((Fin.zero_le i).not_gt h)⟩
  exact .inl (by omega)

lemma low_even {d : ℕ} {S : Finset (Vertex (2*d+1+1))} (h : Initial S)
    (v : 2*S.card ≤ 2^(2*d+1+1)) (b : Bool) : slab S 0 b ⊆ low d := by
  have g := initial_below h (by have := early_count d; omega) (early d)
  intro x u
  have t := (mem_filter.mp (g (mem_slab.mp u))).2
  simpa only [cut_add] using t

lemma Meet.even_count {d : ℕ} {S T : Finset (Vertex (2*d+1+1))} (m : Meet S T)
    (a : Initial S) (b : Initial T) (v : 2*S.card ≤ 2^(2*d+1+1))
    (w : 2*T.card ≤ 2^(2*d+1+1)) :
    S.card + T.card + center (2*d+1+1) ≤ 2^(2*d+1+1) := by
  have f (i) := (m.opposite 0 i).odd_count (low_even a v i) (low_even b w _)
  have p := f true
  have q := f false
  rw [cardinal 0 S,cardinal 0 T,Fintype.sum_bool,Fintype.sum_bool,center_even,pow_succ]
  simp only [Bool.not_true,Bool.not_false] at p q
  omega

theorem balanced (z : 0 < n) (m : Meet A B) (a : 2*A.card ≤ 2^n) (b : 2*B.card ≤ 2^n) :
    A.card + B.card + center n ≤ 2^n := by
  obtain ⟨S,T,j,k,p,q,v⟩ := compression n _ _ m
  rw [← p] at a ⊢
  rw [← q] at b ⊢
  obtain ⟨d,w⟩ : ∃ d, n = 2*d+1 ∨ n = 2*d+1+1 := ⟨(n-1)/2,by omega⟩
  rcases w with rfl|rfl
  · exact v.odd_count (low_odd j a) (low_odd k b)
  exact v.even_count j k a b

end
end Channel.Harper

import Channel.CompressPairs

/-! Lower and middle levels of the odd Boolean cube. The section
sums and binomial coefficients here are exact, including the two
smallest nonempty dimensions. -/
namespace Channel.Harper
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ} {x y z : Vertex n} {A B : Finset (Vertex n)}

def ones (x : Vertex n) := univ.filter fun i => x i = true

def zeros (x : Vertex n) := univ.filter fun i => x i = false

def level (n d : ℕ) := univ.filter fun x : Vertex n => wt x = d

def low (d : ℕ) := univ.filter fun x : Vertex (2*d+1) => wt x ≤ d

def center (n : ℕ) := n.choose (n/2)

lemma center_pos (n : ℕ) : 0 < center n := Nat.choose_pos (by omega)

lemma full (n : ℕ) : Fintype.card (Vertex n) = 2^n := by
  simp [Vertex]

@[simp] lemma count_ones (x : Vertex n) : (ones x).card = wt x := by
  rw [ones,card_filter]
  exact sum_congr rfl fun i _ => by cases x i <;> simp

@[simp] lemma count_zeros (x : Vertex n) : (zeros x).card = wt (flip x) := by
  rw [← count_ones]
  simp [ones,flip,zeros]

lemma ones_inj : Function.Injective (ones (n:=n)) := by
  intro x y h
  funext i
  have t : i ∈ ones x ↔ i ∈ ones y := h ▸ Iff.rfl
  simp only [ones,mem_filter,mem_univ,true_and] at t
  cases a : x i <;> cases b : y i <;> simp [a,b] at t ⊢

lemma count_level (n d : ℕ) : (level n d).card = n.choose d := by
  have t : (level n d).image ones = powersetCard d (univ : Finset (Fin n)) := by
    ext z
    constructor
    · intro w
      obtain ⟨x,p,rfl⟩ := mem_image.mp w
      exact mem_powersetCard.mpr ⟨subset_univ _,(count_ones _).trans (mem_filter.mp p).2⟩
    intro w
    let x (i : Fin n) := decide (i ∈ z)
    have v : ones x = z := by ext; simp [ones,x]
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,by rw [← count_ones,v]; exact (mem_powersetCard.mp w).2⟩,v⟩
  replace t := congrArg Finset.card t
  rw [card_image_of_injective _ ones_inj,card_powersetCard,card_univ,Fintype.card_fin] at t
  exact t

lemma low_count (d : ℕ) : (low d).card + (low d).card = 2^(2*d+1) := by
  have t : (low d).image flip = (low d)ᶜ := by
    ext y
    have e := wt_flip y
    constructor
    · intro z
      obtain ⟨x,g,rfl⟩ := mem_image.mp z
      have u := (mem_filter.mp g).2
      have v := wt_flip x
      simp only [low,mem_compl,mem_filter,mem_univ,true_and]
      omega
    intro h
    simp only [low,mem_compl,mem_filter,mem_univ,true_and] at h
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,by omega⟩,flip_flip y⟩
  have g := card_add_card_compl (low d)
  rw [← t,card_image_of_injective _ flip_injective,full] at g
  exact g

lemma initial_below (h : Initial A) (a : A.card ≤ B.card)
    (b : ∀ x ∈ B, ∀ y ∉ B, Earlier x y) : A ⊆ B := by
  intro y v
  by_contra q
  have u : B ⊆ A := fun x w => h (b x w y q) v
  exact q ((eq_of_subset_of_card_le u a).symm ▸ v)

lemma low_odd {d : ℕ} {S : Finset (Vertex (2*d+1))} (h : Initial S)
    (v : 2*S.card ≤ 2^(2*d+1)) : S ⊆ low d := by
  apply initial_below h (by have := low_count d; omega)
  simp only [low,mem_filter,mem_univ,true_and]
  intro x u y j
  exact Or.inl (by omega)

lemma center_odd (d : ℕ) : center (2*d+1) = (2*d+1).choose d := by
  rw [center,show (2*d+1)/2=d by omega]

lemma center_even (d : ℕ) : center (2*d+1+1) = 2*center (2*d+1) := by
  have t := Nat.choose_symm (n:=2*d+1) (k:=d) (by omega)
  rw [show 2*d+1-d=d+1 by omega] at t
  rw [center_odd,center,show (2*d+1+1)/2=d+1 by omega,Nat.choose_succ_succ,t]
  omega

end
end Channel.Harper

module

public import OAI.NumberTheory.RankCircuits.XL.Auto.Flag
public import OAI.NumberTheory.RankCircuits.XL.Auto.Center

/-!
# Product levels
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology

/-- A subgroup at each prime. -/
abbrev Level := ∀ q : Primes, Subgroup (Kq q)

namespace Level

variable (L : Level)

/-- Open subgroup. -/
structure Good : Prop where
  isOpen : ∀ q, IsOpen (L q : Set (Kq q))
  eventually_top : ∀ᶠ q in cofinite, L q = ⊤

/-- Contains all integral scalars. -/
def Central : Prop :=
  ∀ q, Subgroup.center (Kq q) ≤ L q

/-- As a subgroup of compact matrices. -/
def ka : Subgroup KA := Subgroup.pi Set.univ L

/-- As a subgroup of GA. -/
def ga : Subgroup GA := L.ka.map ig

lemma mem_ka (k : KA) :
    k ∈ L.ka ↔ ∀ q, k q ∈ L q := by simp [ka, Subgroup.mem_pi]

lemma mem_ga (g : GA) :
    g ∈ L.ga ↔ ∃ k ∈ L.ka, ig k = g := Iff.rfl

@[simp] lemma ig_mem_ga (k : KA) : ig k ∈ L.ga ↔ k ∈ L.ka := by
  simp [mem_ga, ig_injective.eq_iff]

@[simp] lemma single_mem_ka (q : Primes) (x : Kq q) :
    KA.single q x ∈ L.ka ↔ x ∈ L q := by
  rw [mem_ka]
  constructor
  · intro h
    simpa using h q
  · intro h l
    rcases eq_or_ne l q with rfl|n
    · simpa
    · simp [n]

@[simp] lemma hereK_mem_ga (q : Primes) (x : Kq q) :
    hereK q x ∈ L.ga ↔ x ∈ L q := by
  rw [← ig_single, ig_mem_ga, single_mem_ka]


lemma mem_ga_iff (g : GA) :
    g ∈ L.ga ↔ ∀ q, evG q g ∈ (L q).map (kin q) := by
  constructor
  · rintro ⟨k,h,rfl⟩ q
    exact ⟨_, (mem_ka ..).mp h q, rfl⟩
  · intro h
    simp only [Subgroup.mem_map] at h
    choose k hk e using h
    exact ⟨k, (mem_ka ..).mpr hk, GA.ext e⟩

lemma ka_mono : Monotone ka :=
  fun _ _ h _ hk => (mem_ka ..).mpr fun q => h q ((mem_ka ..).mp hk q)

lemma ga_mono : Monotone ga :=
  fun _ _ h => Subgroup.map_mono (ka_mono h)

lemma central_iff :
    L.Central ↔ ∀ q u, GL2.scalar u ∈ L q := by
  constructor
  · exact fun h q u => h q (GL2.scalar_mem_center u)
  · intro h q x hx
    obtain ⟨u,rfl⟩ := (GL2.mem_center _).mp hx
    exact h ..

variable {L} {M : Level}

lemma Good.mono (h : L.Good) (e : L ≤ M) : M.Good where
  isOpen q := Subgroup.isOpen_mono (e q) (h.isOpen q)
  eventually_top := h.eventually_top.mono fun q hq => top_unique (hq ▸ e q)

lemma Central.mono (h : L.Central) (e : L ≤ M) : M.Central :=
  fun q => (h q).trans (e q)

lemma Central.le_ka (h : L.Central) : Subgroup.center KA ≤ L.ka :=
  fun _ hk => (mem_ka ..).mpr fun q => h q ((KA.mem_center _).mp hk q)

lemma good_top : Good ⊤ where
  isOpen _ := isOpen_univ
  eventually_top := Eventually.of_forall fun _ => rfl

lemma central_top : Central ⊤ := fun _ => le_top

lemma Good.inf (h : L.Good) (h' : M.Good) : Good (L ⊓ M) where
  isOpen q := (h.isOpen q).inter (h'.isOpen q)
  eventually_top := by
    filter_upwards [h.eventually_top, h'.eventually_top] with q h1 h2
    change L q ⊓ M q = _
    simp [h1,h2]

lemma Central.inf (h : L.Central) (h' : M.Central) : Central (L ⊓ M) :=
  fun q => le_inf (h q) (h' q)

/-- Add integral center. -/
def plus (L : Level) : Level :=
  fun q => L q ⊔ Subgroup.center _

lemma le_plus (L : Level) : L ≤ L.plus :=
  fun _ => le_sup_left

lemma central_plus (L : Level) : L.plus.Central :=
  fun _ => le_sup_right

lemma Good.plus (h : L.Good) : L.plus.Good := h.mono (le_plus _)

lemma plus_mono : Monotone plus :=
  fun _ _ h q => sup_le_sup (h q) le_rfl

lemma plus_le (h : L ≤ M) (c : M.Central) : L.plus ≤ M :=
  fun q => sup_le (h q) (c q)

section Set

variable (L) (q : Primes) (U : Subgroup (Kq q))

/-- Local replacement. -/
def set : Level := Function.update L q U

@[simp] lemma set_self : L.set q U q = U := Function.update_self ..

@[simp] lemma set_ne {l : Primes} (h : l ≠ q) : L.set q U l = L l :=
  Function.update_of_ne h ..

@[simp] lemma set_same : L.set q (L q) = L := by simp [set]

@[simp] lemma set_set (V : Subgroup (Kq q)) :
    (L.set q U).set q V = L.set q V := by simp [set]

variable {L q U}

lemma Good.set (h : L.Good) (u : IsOpen (U : Set (Kq q))) :
    (L.set q U).Good where
  isOpen l := by
    rcases eq_or_ne l q with rfl|n
    · rwa [set_self]
    · rw [set_ne _ _ _ n]
      exact h.isOpen _
  eventually_top := by
    filter_upwards [h.eventually_top, eventually_cofinite_ne q] with l hl n
    rwa [set_ne _ _ _ n]

lemma Central.set (h : L.Central) (u : Subgroup.center _ ≤ U) :
    (L.set q U).Central := by
  intro l
  rcases eq_or_ne l q with rfl|n
  · rwa [set_self]
  · rw [set_ne _ _ _ n]
    exact h l

lemma set_mono {V : Subgroup (Kq q)} (h : L ≤ M) (u : U ≤ V) :
    L.set q U ≤ M.set q V := by
  intro l
  rcases eq_or_ne l q with rfl|n
  · simpa
  · simpa [n] using h l

lemma set_le (h : U ≤ L q) : L.set q U ≤ L := by
  simpa using set_mono (le_refl L) h

lemma le_set (h : L q ≤ U) : L ≤ L.set q U := by
  simpa using set_mono (le_refl L) h

end Set

lemma Good.isOpen_ka (h : L.Good) : IsOpen (L.ka : Set KA) := by
  have e : (L.ka : Set KA) =
      {q | L q ≠ ⊤}.pi (fun q => (L q : Set (Kq q))) := by
    ext k
    simp only [SetLike.mem_coe, mem_ka, Set.mem_pi, Set.mem_ofPred_eq]
    exact ⟨fun e q _ => e q, fun e q => by
      by_cases u : L q = ⊤
      · simp [u]
      · exact e q u⟩
  rw [e]
  exact isOpen_set_pi h.eventually_top (fun q _ => h.isOpen q)

lemma Good.isOpen_ga (h : L.Good) : IsOpen (L.ga : Set GA) :=
  isOpenEmbedding_ig.isOpenMap _ h.isOpen_ka

lemma Good.isClosed_ka (h : L.Good) : IsClosed (L.ka : Set KA) :=
  Subgroup.isClosed_of_isOpen _ h.isOpen_ka

lemma Good.compact_ka (h : L.Good) : IsCompact (L.ka : Set KA) :=
  h.isClosed_ka.isCompact

lemma Good.compact_ga (h : L.Good) : IsCompact (L.ga : Set GA) :=
  h.compact_ka.image continuous_ig

end Level

end OAI.NumberTheory.RankCircuits.XL.Auto

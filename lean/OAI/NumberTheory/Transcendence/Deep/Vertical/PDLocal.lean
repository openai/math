module

public import OAI.NumberTheory.Transcendence.Deep.RZ.Basic
public import OAI.NumberTheory.Transcendence.Deep.RootSeq
public import OAI.NumberTheory.Transcendence.Deep.PDSymbol

/-!
# PD functions on Riemann-Zariski subsets

`RZ.PDLocal`, `RZ.PDAdic`: local representability predicates.
We pass directly with values in period rings of valuation rings;
no sheaf theory needed.

Since regular functions on a domain are an intersection of valuation
rings here (within an algebraically closed field), reduction modulo
p-powers is detected valuation by valuation. Thus the same holds
for PD filtration membership. This lets us read symbols of locally
represented PD functions valued in a given filtration.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.RZ
open Deep Set Filter Topology

variable {K : Type*} [Field K] {p : ℕ}
  {U V : Set (RZ K)} {x : RZ K}

/-- Mapping an everywhere regular element into a valuation ring. -/
def regularStalk (hx : x ∈ U) : regular U →+* x.ring :=
  Subring.inclusion (T := x.ring.toSubring) (fun _ ha ↦ ha x hx)

@[simp] theorem regularStalk_val (hx : x ∈ U) (a : regular U) :
    (regularStalk hx a : K) = a := rfl

theorem regularStalk_red_zero {m : ℕ} (hm : (m : K) ≠ 0)
    (a : Red m (regular U))
    (h : ∀ (v : RZ K) (hv : v ∈ U), Red.map m (regularStalk hv) a = 0) : a = 0 := by
  obtain ⟨a,rfl⟩ := Red.surj _ _ a
  rw [Red.zero]
  have hreg : (a : K) / m ∈ regular U := by
    intro v hv
    specialize h v hv
    rw [Red.map_of, Red.zero] at h
    obtain ⟨c,hc⟩ := h
    have e : (a : K) = (m : K) * c := by simpa using congrArg (↑· : v.ring → K) hc
    rw [e, mul_div_cancel_left₀ _ hm]
    exact c.property
  exact ⟨⟨_, hreg⟩, Subtype.ext (by simp [mul_div_cancel₀ _ hm])⟩

theorem regular_isIntegrallyClosedIn (U : Set (RZ K)) :
    IsIntegrallyClosedIn (regular U) K := by
  have h : U ⊆ RZ.over ((regular U : Subring K) : Set K) := over_regular.mpr subset_rfl
  exact isIntegrallyClosedIn_iff.mpr ⟨Subtype.val_injective, fun {z} hz ↦
    ⟨⟨z,regular_anti h (mem_regular_over_subring.mpr hz)⟩,rfl⟩⟩

theorem regular_aic [IsAlgClosed K] (U : Set (RZ K)) : IsAIC (regular U) :=
  letI := regular_isIntegrallyClosedIn U
  IsAIC.of_isIntegrallyClosedIn ((IsAIC.iff_isAlgClosed K).mpr inferInstance)

def restrictRoots [NeZero p] (v : RootSeq p K) (h : v.z 0 ∈ regular U) :
    RootSeq p (regular U) where
  z n := ⟨_, fun y hy ↦ v.z_mem _ (h y hy) n⟩
  compat n := Subtype.ext (v.compat n)

theorem restrictRoots_stalk [NeZero p] (v : RootSeq p K) (h : v.z 0 ∈ regular U) (hx : x ∈ U) :
    (restrictRoots v h).map (regularStalk hx) = v.restrict x.ring (h x hx) := rfl

variable [Fact p.Prime]

def restrictCyclo (e : Cyclo p K) (U : Set (RZ K)) : Cyclo p (regular U) where
  z n := ⟨_, fun y _ ↦ e.val_mem y.ring n⟩
  start := Subtype.ext e.start
  compat n := Subtype.ext (e.compat n)
  primitive := by
    apply Subtype.ext
    simpa using e.primitive

theorem restrictCyclo_stalk (e : Cyclo p K) (hx : x ∈ U) :
    (restrictCyclo e U).map (regularStalk hx) = e.valuationRestriction x.ring := rfl

variable [CharZero K] [IsAlgClosed K]

instance (U : Set (RZ K)) : FontaineBase p (regular U) :=
  (regular_aic U).fontaineBase (NeZero.ne _)

variable {L N : ℕ∞}

abbrev PDFamily (p : ℕ) [Fact p.Prime] (U : Set (RZ K)) (L N : ℕ∞) :=
  ∀ y : U, PD p y.val.ring L N

/-- Local representability in PD of the regular ring. -/
def PDLocal (s : PDFamily p U L N) : Prop :=
  ∀ x : U, ∃ V ⊆ U, V ∈ 𝓝[U] x.val ∧ ∃ a : PD p (regular V) L N,
    ∀ (y : U) (hy : y.val ∈ V), s y = PD.map p L N (regularStalk hy) a

/-- Local representability at every p-power exponent. -/
def PDAdic (s : PDFamily p U L ⊤) : Prop :=
  ∀ n : ℕ, PDLocal (fun y ↦ PD.proj n (s y))

namespace PDLocal

variable {s t : PDFamily p U L N}

theorem of_regular (a : PD p (regular U) L N) :
    PDLocal (fun y : U ↦ PD.map p L N (regularStalk y.property) a) :=
  fun _ ↦ ⟨U, subset_rfl, self_mem_nhdsWithin, a, fun _ _ ↦ rfl⟩

theorem lower {L' N' : ℕ∞} (hs : PDLocal s) (hl : L' ≤ L) (hn : N' ≤ N) :
    PDLocal (fun y ↦ PD.lower hl hn (s y)) := by
  intro v
  obtain ⟨V,hV,hv,a,ha⟩ := hs v
  exact ⟨V,hV,hv, PD.lower hl hn a, fun y hy ↦ by beta_reduce; rw [ha y hy, PD.lower_map]⟩

theorem adic {s : PDFamily p U L ⊤} (hs : PDLocal s) :
    PDAdic s := fun _ ↦ hs.lower _ _

private theorem shrink {W : Set (RZ K)} (a : PD p (regular V) L N)
    (ha : ∀ (y : U) (hy : y.val ∈ V), s y = PD.map p L N (regularStalk hy) a)
    (h : W ⊆ V) :
    ∃ b : PD p (regular W) L N,
      ∀ (y : U) (hy : y.val ∈ W), s y = PD.map p L N (regularStalk hy) b :=
  ⟨PD.map _ _ _ (Subring.inclusion (regular_anti h)) a,
    fun y hy ↦ by rw [ha y (h hy), ← PD.map_comp]; rfl⟩

private theorem two (hs : PDLocal s) (ht : PDLocal t) (v : U) :
    ∃ V ⊆ U, V ∈ 𝓝[U] v.val ∧ ∃ a b : PD p (regular V) L N,
      (∀ (y : U) (hy : y.val ∈ V), s y = PD.map p L N (regularStalk hy) a) ∧
      (∀ (y : U) (hy : y.val ∈ V), t y = PD.map p L N (regularStalk hy) b) := by
  obtain ⟨V,hV,hv,a,ha⟩ := hs v
  obtain ⟨W,-,hw,b,hb⟩ := ht v
  obtain ⟨a',ha'⟩ := shrink a ha (show V ∩ W ⊆ V from inter_subset_left)
  obtain ⟨b',hb'⟩ := shrink b hb (show V ∩ W ⊆ W from inter_subset_right)
  exact ⟨_, inter_subset_left.trans hV, inter_mem hv hw, a', b', ha', hb'⟩

theorem zero : PDLocal (0 : PDFamily p U L N) :=
  fun _ ↦ ⟨U, subset_rfl, self_mem_nhdsWithin, 0, fun _ _ ↦ (map_zero _).symm⟩

theorem one : PDLocal (1 : PDFamily p U L N) :=
  fun _ ↦ ⟨U, subset_rfl, self_mem_nhdsWithin, 1, fun _ _ ↦ (map_one _).symm⟩

theorem neg (hs : PDLocal s) : PDLocal (-s) := by
  intro v
  obtain ⟨V,hV,hv,a,ha⟩ := hs v
  exact ⟨V,hV,hv,-a, fun y hy ↦ by rw [Pi.neg_apply,ha y hy,map_neg]⟩

theorem add (hs : PDLocal s) (ht : PDLocal t) : PDLocal (s + t) := by
  intro v
  obtain ⟨V,hV,hv,a,b,ha,hb⟩ := two hs ht v
  exact ⟨V,hV,hv,a + b, fun y hy ↦ by rw [Pi.add_apply,ha y hy,hb y hy,map_add]⟩

theorem mul (hs : PDLocal s) (ht : PDLocal t) : PDLocal (s * t) := by
  intro v
  obtain ⟨V,hV,hv,a,b,ha,hb⟩ := two hs ht v
  exact ⟨V,hV,hv,a * b, fun y hy ↦ by rw [Pi.mul_apply,ha y hy,hb y hy,map_mul]⟩

def subring (p : ℕ) [Fact p.Prime] (U : Set (RZ K)) (L N : ℕ∞) :
    Subring (PDFamily p U L N) where
  carrier := {s | PDLocal s}
  zero_mem' := zero
  one_mem' := one
  add_mem' := add
  mul_mem' := mul
  neg_mem' := neg

variable (L N)

theorem zp (c : ℤ_[p]) :
    PDLocal (U := U) (fun y ↦ algebraMap ℤ_[p] (PD p y.val.ring L N) c) :=
  fun _ ↦ ⟨U, subset_rfl, self_mem_nhdsWithin, algebraMap _ _ c,
    fun _ hy ↦ (PD.whole ..).zp_ext _ ((PD.map p L N (regularStalk hy)).comp _) _⟩

theorem teich (v : RootSeq p K) (h : v.z 0 ∈ regular U) :
    PDLocal (fun y : U ↦ (v.restrict y.val.ring (h _ y.property)).teich L N) :=
  fun _ ↦ ⟨U, subset_rfl, self_mem_nhdsWithin, (restrictRoots v h).teich L N,
    fun _ hy ↦ (RootSeq.map_teich (restrictRoots v h) (regularStalk hy) ..).symm⟩

theorem cyclo_value {F : ∀ (R : Type _), [CommRing R] → [FontaineBase p R] →
      Cyclo p R → PD p R L N}
    (hF : ∀ {R S} [CommRing R] [CommRing S] [FontaineBase p R] [FontaineBase p S]
      (f : R →+* S) (e), PD.map p L N f (F R e) = F S (e.map f))
    (e : Cyclo p K) :
    PDLocal (fun y : U ↦ F _ (e.valuationRestriction y.val.ring)) :=
  fun _ ↦ ⟨U, subset_rfl, self_mem_nhdsWithin, F _ (restrictCyclo e U),
    fun _ hy ↦ (hF (regularStalk hy) (restrictCyclo e U)).symm⟩

variable {L N}

/-- Leading symbols are regular functions modulo the same power of p. -/
theorem symMod {n i : ℕ} (hi : (i : ℕ∞) < L)
    (e : Cyclo p K) {s : PDFamily p U L n} (hs : PDLocal s)
    (hf : ∀ y : U, s y ∈ PD.fil p y.val.ring L n i)
    (v : U) :
    ∃ V ⊆ U, V ∈ 𝓝[U] v.val ∧ ∃ a : regular V, ∀ (y : U) (hy : y.val ∈ V),
      PD.symMod (e.valuationRestriction y.val.ring) i (s y) =
        Red.of (p^n) _ (regularStalk hy a) := by
  obtain ⟨V,hV,hv,b,hb⟩ := hs v
  have hfil : b ∈ PD.fil p (regular V) L n i := by
    refine PD.fil_detect (fun y : V ↦ regularStalk y.property)
      (fun _ h ↦ regularStalk_red_zero (NeZero.ne _) _ (fun _ hy ↦ h ⟨_,hy⟩)) (fun y ↦ ?_)
    rw [← hb ⟨y.val,hV y.property⟩ y.property]; exact hf ⟨y.val,hV y.property⟩
  obtain ⟨a,ha⟩ := Red.surj _ _ (PD.symMod (restrictCyclo e V) i b)
  refine ⟨V,hV,hv,a,fun y hy ↦ ?_⟩
  rw [hb y hy, ← restrictCyclo_stalk e hy, PD.symMod_map _ hi _ hfil, ← ha, Red.map_of]

end PDLocal

namespace PDAdic

variable {s t : PDFamily p U L ⊤}

theorem add (hs : PDAdic s) (ht : PDAdic t) : PDAdic (s+t) := by
  intro n
  simp only [Pi.add_apply, map_add]
  exact (hs n).add (ht n)

theorem mul (hs : PDAdic s) (ht : PDAdic t) : PDAdic (s*t) := by
  intro n
  simp only [Pi.mul_apply, map_mul]
  exact (hs n).mul (ht n)

theorem neg (hs : PDAdic s) : PDAdic (-s) := by
  intro n
  simp only [Pi.neg_apply, map_neg]
  exact (hs n).neg

def subring (p : ℕ) [Fact p.Prime] (U : Set (RZ K)) (L : ℕ∞) :
    Subring (PDFamily p U L ⊤) where
  carrier := {s | PDAdic s}
  zero_mem' := PDLocal.zero.adic
  one_mem' := PDLocal.one.adic
  add_mem' := add
  mul_mem' := mul
  neg_mem' := neg

end PDAdic

end OAI.NumberTheory.Transcendence.RZ

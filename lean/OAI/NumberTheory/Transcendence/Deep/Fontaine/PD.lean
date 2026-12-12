module

public import OAI.NumberTheory.Transcendence.Deep.Fontaine.Ainf
public import OAI.NumberTheory.Transcendence.Deep.Fontaine.EnvelopeDP

/-!
# Truncated crystalline coefficients

`PD p R L N` denotes the p-completed divided-power envelope
of ker θ in Ainf, truncated by (closed) divided filtration L
and p^N, with infinite L, N allowed. At infinite levels both,
this is `AC p R` (A_crys).

We use the principal kernel theorem, so the uniform theory
of principal envelopes applies (EnvelopeDP). Here we give
the concrete interface including filtered PD ideals, universal
properties, and level transition maps.

The divided powers are on J = filtration one plus (p), with
canonical powers on p. They restrict to filtration one. That
restriction is useful for mapping out at finite exponent N
to targets without PD on p.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.Deep

noncomputable section

open DivSeq

universe u

section
variable (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] [FontaineBase p R]
  (L N : ℕ∞)

private def pdWitness : Witness.{u,u} p (Ainf.ξ (FontaineBase.root p R)) L N :=
  Classical.choice (exists_model (Ainf.whole p R) (Ainf.strict _) L N)

/-- p-completed principal envelope with cutoff L and exponent N.
See the module documentation. -/
def PD : Type u :=
  (pdWitness p R L N).R
deriving CommRing

/-- The A-crystalline ring. -/
abbrev AC := PD p R ⊤ ⊤

end

namespace PD

variable (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] [FontaineBase p R]
  (L N : ℕ∞)

private def initial :
    DivSeq (Ainf.ξ (FontaineBase.root p R)) (PD p R L N) :=
  (pdWitness p R L N).d

private lemma init : (initial p R L N).Model p L N :=
  (pdWitness p R L N).model

/-- Closed divided filtration. -/
def fil (i : ℕ) : Ideal (PD p R L N) :=
  (init p R L N).fil i

/-- PD ideal including p. -/
def J : Ideal (PD p R L N) :=
  (init p R L N).J

def dp : DividedPowers (fil p R L N 1) :=
  (init p R L N).powers.dpFil

def dpJ : DividedPowers (J p R L N) :=
  (init p R L N).powers.dp

lemma whole : Whole (p : PD p R L N) :=
  (init p R L N).whole

instance : Algebra ℤ_[p] (PD p R L N) :=
  (whole p R L N).fromZp.toAlgebra

lemma regular : IsRegular (p : PD p R L ⊤) :=
  (init p R L ⊤).regular

lemma killed (n : ℕ) : (p : PD p R L n)^n = 0 :=
  (init p R L n).killed le_rfl

lemma p_mem : (p : PD p R L N) ∈ J p R L N :=
  (init p R L N).p_memJ

lemma fil_J : fil p R L N 1 ≤ J p R L N :=
  (init p R L N).fil_memJ

lemma dpJ_p (n) :
    (dpJ p R L N).dpow n p = (whole p R L N).fromZp (Model.pDP p n) :=
  (init p R L N).powers.dp_p n

variable {p R}

/-- Ainf structure map. -/
def of : Ainf p R →+* PD p R L N :=
  (initial p R L N).base

lemma of_ξ (e : Cyclo p R) : of L N (Ainf.ξ e) ∈ fil p R L N 1 :=
  Ideal.mem_of_dvd _ (map_dvd _ (Ainf.ξ_dvd (FontaineBase.root p R) e))
    (init p R L N).z_mem

lemma of_ξJ (e : Cyclo p R) : of L N (Ainf.ξ e) ∈ J p R L N :=
  fil_J _ _ _ _ (of_ξ _ _ _)

/-- Divided powers of the generator. -/
def γ (e : Cyclo p R) (i : ℕ) : PD p R L N :=
  (dp p R L N).dpow i (of L N (Ainf.ξ e))

lemma dp_ξ (e : Cyclo p R) (i) :
    (dp p R L N).dpow i (of L N (Ainf.ξ e)) = γ L N e i := by rfl

lemma dp_eq {x} (hx : x ∈ fil p R L N 1) (i) :
    (dp p R L N).dpow i x = (dpJ p R L N).dpow i x :=
  (init p R L N).powers.dpFil_eq i hx

lemma dpJ_ξ (e : Cyclo p R) (i) :
    (dpJ p R L N).dpow i (of L N (Ainf.ξ e)) = γ L N e i := by
  rw [← dp_eq _ _ (of_ξ L N e),dp_ξ]

/-- The sequence for any choice of generator. -/
@[expose] def seq (e : Cyclo p R) : DivSeq (Ainf.ξ e) (PD p R L N) where
  base := of L N
  g := γ L N e
  zero := by rw [← dp_ξ]; exact DividedPowers.dpow_zero _ (of_ξ _ _ _)
  one := by rw [← dp_ξ]; exact DividedPowers.dpow_one _ (of_ξ _ _ _)
  mul i j := by simp only [← dp_ξ]; exact DividedPowers.mul_dpow _ (of_ξ _ _ _)

@[simp] lemma seq_base (e : Cyclo p R) :
    (seq L N e).base = of L N := rfl

@[simp] lemma seq_g (e : Cyclo p R) :
    (seq L N e).g = γ L N e := rfl

lemma term (e : Cyclo p R) (i a) :
    (seq L N e).term i a = of L N a * γ L N e i := rfl

private lemma seq_ext {A D : Type*} [CommRing A] [CommRing D] {z : A}
    {d e : DivSeq z D} (h : d.base = e.base) (k : ∀ i, d.g i = e.g i) : d = e := by
  cases d; cases e; congr; exact funext k

private lemma seq_init :
    seq L N (FontaineBase.root p R) = initial p R L N :=
  seq_ext rfl (fun i => (init p R L N).powers.dpFil_z i)

lemma divides (e e' : Cyclo p R) : (seq L N e).Divides (seq L N e') :=
  Divides.ofDP _ (dp p R L N) (of_ξ L N e) (of_ξ L N e') (Ainf.ξ_dvd _ _)

lemma model (e : Cyclo p R) : (seq L N e).Model p L N := by
  have h : (seq L N (FontaineBase.root p R)).Model p L N := by
    rw [seq_init]; exact init p R L N
  exact h.of_divides (divides ..) (divides ..)

variable {L N}

lemma mem_fil (e : Cyclo p R) (i) (x) :
    x ∈ fil p R L N i ↔ x ∈ (seq L N e).closed p i := by
  rw [fil,Model.mem_fil,← seq_init]
  exact ⟨fun hx => (divides ..).closed p i hx, fun hx => (divides ..).closed p i hx⟩

lemma mem_J (e : Cyclo p R) (x) :
    x ∈ J p R L N ↔ x ∈ (seq L N e).near p 1 1 := by
  rw [J,Model.memJ,← seq_init]
  exact ⟨fun hx => (divides ..).near p 1 1 hx, fun hx => (divides ..).near p 1 1 hx⟩

lemma fil_eq (e : Cyclo p R) (i) : fil p R L N i = (model L N e).fil i :=
  Ideal.ext fun x => (mem_fil e i x).trans ((model L N e).mem_fil _ _).symm

lemma J_eq (e : Cyclo p R) : J p R L N = (model L N e).J :=
  Ideal.ext fun x => (mem_J e x).trans ((model L N e).memJ _).symm

/-! Filtered structure -/

variable {i j : ℕ}

lemma mem_zero (x : PD p R L N) : x ∈ fil p R L N 0 := by
  rw [mem_fil (FontaineBase.root p R)]
  exact (model ..).dense _

lemma fil_zero (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] [FontaineBase p R]
    (L N : ℕ∞) : fil p R L N 0 = ⊤ :=
  top_unique (fun x _ => mem_zero x)

lemma fil_anti (h : i ≤ j) : fil p R L N j ≤ fil p R L N i := by
  intro x hx
  rw [mem_fil (FontaineBase.root p R)] at hx ⊢
  exact DivSeq.closed_anti _ _ h hx

lemma vanish (hi : L ≤ i) {x} (hx : x ∈ fil p R L N i) : x = 0 := by
  rw [mem_fil (FontaineBase.root p R)] at hx
  exact (model ..).closed_vanish hi hx

lemma fil_bot (hi : L ≤ i) : fil p R L N i = ⊥ :=
  bot_unique (fun _ hx => vanish hi hx)

lemma sep {x} (hx : ∀ k, x ∈ fil p R L N k) : x = 0 :=
  (model L N (FontaineBase.root p R)).sep (fun k => (mem_fil _ _ _).mp (hx k))

lemma mul_fil {x y} (hx : x ∈ fil p R L N i) (hy : y ∈ fil p R L N j) :
    x*y ∈ fil p R L N (i+j) := by
  rw [mem_fil (FontaineBase.root p R)] at hx hy ⊢
  exact DivSeq.closed_mul _ hx hy

lemma fil_mul (i j) : fil p R L N i * fil p R L N j ≤ fil p R L N (i+j) :=
  Ideal.mul_le.mpr (fun _ hx _ hy => mul_fil hx hy)

lemma pow_fil {x} (hx : x ∈ fil p R L N i) (k : ℕ) :
    x^k ∈ fil p R L N (k*i) := by
  induction k with
  | zero => rw [zero_mul]; exact mem_zero _
  | succ k ih => rw [pow_succ,Nat.succ_mul]; exact mul_fil ih hx

lemma dpJ_fil (hi : 0 < i) {x} (hx : x ∈ fil p R L N i) (k) :
    (dpJ p R L N).dpow k x ∈ fil p R L N (k*i) :=
  (init p R L N).powers.dp_fil hi.ne' hx k

lemma dp_fil (hi : 0 < i) {x} (hx : x ∈ fil p R L N i) (k) :
    (dp p R L N).dpow k x ∈ fil p R L N (k*i) := by
  rw [dp_eq _ _ (fil_anti hi hx)]
  exact dpJ_fil hi hx k

lemma dp_mem {x} (hx : x ∈ fil p R L N 1) (k) :
    (dp p R L N).dpow k x ∈ fil p R L N k := by
  simpa using dp_fil Nat.one_pos hx k

lemma dp_vanish (hi : L ≤ i) {x} (hx : x ∈ fil p R L N 1) :
    (dp p R L N).dpow i x = 0 :=
  vanish hi (dp_mem hx i)

lemma J_decomp (x) :
    x ∈ J p R L N ↔ ∃ y ∈ fil p R L N 1, (p : PD p R L N) ∣ x-y := by
  rw [mem_J (FontaineBase.root p R)]
  constructor
  · intro hx
    obtain ⟨y,hy,h⟩ := DivSeq.mem_near _ |>.mp hx
    rw [pow_one] at h
    exact ⟨y,(mem_fil _ _ _).mpr (DivSeq.tail_closed _ _ _ hy),h⟩
  · rintro ⟨y,hy,h⟩
    rw [mem_fil (FontaineBase.root p R)] at hy
    exact DivSeq.near_of _ (DivSeq.closed_near _ _ _ _ hy) (by rwa [pow_one])

lemma saturated {x} (k : ℕ) (hx : (p : PD p R L ⊤)^k * x ∈ fil p R L ⊤ i) :
    x ∈ fil p R L ⊤ i := by
  rw [mem_fil (FontaineBase.root p R)] at hx ⊢
  exact (model ..).sat_closed k hx

lemma of_mem_top (e : Cyclo p R) (hi : (i : ℕ∞) ≤ L) (a) :
    of L ⊤ a ∈ fil p R L ⊤ i ↔ Ainf.ξ e ^ i ∣ a :=
  (mem_fil e i _).trans ((model L ⊤ e).base_closed hi a)

lemma step (e : Cyclo p R) {x} (hx : x ∈ fil p R L N i) :
    ∃ a, x - of L N a * γ L N e i ∈ fil p R L N (i+1) := by
  simp only [mem_fil e] at hx ⊢
  exact (model ..).closed_step hx

section
variable (L N) (e : Cyclo p R)

lemma γ_mem (i) : γ L N e i ∈ fil p R L N i := by
  rw [← dp_ξ]; exact dp_mem (of_ξ L N e) i

lemma γ_zero : γ L N e 0 = 1 := (seq L N e).zero

lemma γ_one : γ L N e 1 = of L N (Ainf.ξ e) := (seq L N e).one

lemma γ_mul (i j) :
    γ L N e i * γ L N e j = (i+j).choose i * γ L N e (i+j) :=
  (seq L N e).mul i j

lemma γ_fac (i) : (i.factorial : PD p R L N) * γ L N e i = of L N (Ainf.ξ e) ^ i :=
  (seq L N e).factorial i

lemma γ_vanish (hi : L ≤ i) : γ L N e i = 0 :=
  vanish hi (γ_mem L N e i)

lemma tail_of_finite (finite : L ≠ ⊤ ∨ N ≠ ⊤) (i) :
    (seq L N e).tail i = (seq L N e).closed p i := by
  cases finite with
  | inl h =>
    cases L using ENat.recTopCoe with
    | top => contradiction
    | coe => exact (model ..).tail_eq i
  | inr h =>
    cases N using ENat.recTopCoe with
    | top => contradiction
    | coe => exact (model ..).tail_eq_closed le_rfl i

end

/-- Filtered induction, at all levels except possibly the double-infinite. -/
lemma fil_induction (e : Cyclo p R) (finite : L ≠ ⊤ ∨ N ≠ ⊤)
    {P : (x : PD p R L N) → x ∈ fil p R L N i → Prop}
    (zero : P 0 (zero_mem _))
    (term : ∀ (j) (h : i ≤ j) (a),
      P (of L N a * γ L N e j)
        ((fil p R L N i).mul_mem_left _ (fil_anti h (γ_mem _ _ _ _))))
    (add : ∀ x y hx hy, P x hx → P y hy → P (x+y) (add_mem hx hy))
    {x} (hx : x ∈ fil p R L N i) :
    P x hx := by
  have h y : y ∈ (seq L N e).tail i ↔ y ∈ fil p R L N i := by
    rw [mem_fil e,tail_of_finite _ _ e finite]
  exact DivSeq.band_induction _ (P := fun y hy => P y ((h y).mp hy))
    zero (fun j hj _ a => term j hj a)
    (fun x y _ _ hx hy => add x y _ _ hx hy) ((h x).mpr hx)

lemma induction (e : Cyclo p R) (finite : L ≠ ⊤ ∨ N ≠ ⊤)
    {P : PD p R L N → Prop}
    (zero : P 0)
    (term : ∀ i a, P (of L N a * γ L N e i))
    (add : ∀ x y, P x → P y → P (x+y))
    (x) : P x :=
  fil_induction e finite (P := fun y _ => P y) zero (fun i _ => term i)
    (fun x y _ _ => add x y) (mem_zero x)

lemma fil_span (e : Cyclo p R) (finite : L ≠ ⊤ ∨ N ≠ ⊤) (i) :
    fil p R L N i = Ideal.span (γ L N e '' Set.Ici i) := by
  apply le_antisymm
  · intro x hx
    induction hx using fil_induction e finite with
    | zero => exact zero_mem _
    | term j hj _ =>
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j,hj,rfl⟩)
    | add _ _ _ _ hx hy => exact add_mem hx hy
  · rw [Ideal.span_le]
    rintro _ ⟨j,hj,rfl⟩
    exact fil_anti hj (γ_mem ..)

/-! Universal properties -/

open DividedPowers

variable {S : Type*} [CommRing S] {I : Ideal S}

lemma ext (e : Cyclo p R) (hs : Whole (p : S))
    {f g : PD p R L N →+* S}
    (hb : ∀ a, f (of L N a) = g (of L N a))
    (hg : ∀ i, f (γ L N e i) = g (γ L N e i))
    (x) : f x = g x :=
  (model L N e).ext hs hb hg x

lemma ext_full (hs : Whole (p : S)) (hr : IsRegular (p : S))
    {f g : PD p R L N →+* S}
    (hb : ∀ a, f (of L N a) = g (of L N a))
    (x) : f x = g x :=
  (model L N (FontaineBase.root p R)).ext_full hs hr hb x

lemma ext_dp {δ : DividedPowers I} (hs : Whole (p : S))
    {f g : PD p R L N →+* S}
    (hf : (dp p R L N).IsDPMorphism δ f)
    (hg : (dp p R L N).IsDPMorphism δ g)
    (hb : ∀ a, f (of L N a) = g (of L N a)) (x) : f x = g x := by
  refine ext (FontaineBase.root p R) hs hb (fun i => ?_) x
  rw [← dp_ξ, hf.map_dpow (of_ξ ..), hg.map_dpow (of_ξ ..), hb]

lemma ext_dpJ {δ : DividedPowers I} (hs : Whole (p : S))
    {f g : PD p R L N →+* S}
    (hf : (dpJ p R L N).IsDPMorphism δ f)
    (hg : (dpJ p R L N).IsDPMorphism δ g)
    (hb : ∀ a, f (of L N a) = g (of L N a)) (x) : f x = g x := by
  refine ext (FontaineBase.root p R) hs hb (fun i => ?_) x
  rw [← dpJ_ξ, hf.map_dpow (of_ξJ ..), hg.map_dpow (of_ξJ ..), hb]

lemma lift_seq (e : Cyclo p R) (δ : DividedPowers I)
    (hs : Whole (p : S))
    (kill : ∀ (n : ℕ), N ≤ n → (p : S)^n = 0)
    (f : Ainf p R →+* S) (hξ : f (Ainf.ξ e) ∈ I)
    (vanish : ∀ (i : ℕ), L ≤ i → δ.dpow i (f (Ainf.ξ e)) = 0) :
    ∃ g : PD p R L N →+* S, (∀ a, g (of L N a) = f a) ∧
      ∀ i, g (γ L N e i) = δ.dpow i (f (Ainf.ξ e)) := by
  have k : (DivSeq.ofDP f δ hξ).Target p L N :=
    ⟨hs,fun hi => vanish _ hi,fun hn => kill _ hn⟩
  obtain ⟨g,hg⟩ := (model L N e).exists_lift k
  exact ⟨g,hg.base,hg.g⟩

lemma isDP {n : ℕ} (e : Cyclo p R) (δ : DividedPowers I)
    (f : PD p R L n →+* S)
    (hξ : f (of L n (Ainf.ξ e)) ∈ I)
    (hg : ∀ i, f (γ L n e i) = δ.dpow i (f (of L n (Ainf.ξ e)))) :
    (dp p R L n).IsDPMorphism δ f :=
  (model L n e).dpMorFil (fil_eq e 1) _ (dp_ξ _ _ e) δ f hξ hg

lemma isDPJ (e : Cyclo p R) (δ : DividedPowers I)
    (hs : Whole (p : S))
    (hp : (p : S) ∈ I)
    (hd : ∀ i, δ.dpow i p = hs.fromZp (Model.pDP p i))
    (f : PD p R L N →+* S)
    (hξ : f (of L N (Ainf.ξ e)) ∈ I)
    (hg : ∀ i, f (γ L N e i) = δ.dpow i (f (of L N (Ainf.ξ e)))) :
    (dpJ p R L N).IsDPMorphism δ f :=
  (model L N e).dpMorJ (J_eq e) _ (dpJ_ξ _ _ e) (dpJ_p p R L N) δ f hs hp hd hξ hg

/-- Universal property at finite exponent, no compatibility on p. -/
lemma lift {n : ℕ} (e : Cyclo p R) (δ : DividedPowers I)
    (kill : (p : S)^n = 0)
    (f : Ainf p R →+* S) (hξ : f (Ainf.ξ e) ∈ I)
    (vanish : ∀ (i : ℕ), L ≤ i → δ.dpow i (f (Ainf.ξ e)) = 0) :
    ∃ g : PD p R L n →+* S, (∀ a, g (of L n a) = f a) ∧
      (dp p R L n).IsDPMorphism δ g := by
  have h (k : ℕ) (hk : (n : ℕ∞) ≤ k) : (p : S)^k = 0 :=
    pow_eq_zero_of_le (ENat.natCast_le_natCast.mp hk) kill
  obtain ⟨g,hg,hγ⟩ := lift_seq e δ (Whole.of_nilpotent ⟨n,kill⟩) h f hξ vanish
  exact ⟨g,hg,isDP e δ g (by rwa [hg]) (fun i => by rw [hγ,hg])⟩

/-- Universal property for J, with canonical powers of p. -/
lemma liftJ (e : Cyclo p R) (δ : DividedPowers I)
    (hs : Whole (p : S)) (hp : (p : S) ∈ I)
    (hd : ∀ i, δ.dpow i p = hs.fromZp (Model.pDP p i))
    (kill : ∀ (n : ℕ), N ≤ n → (p : S)^n = 0)
    (f : Ainf p R →+* S) (hξ : f (Ainf.ξ e) ∈ I)
    (vanish : ∀ (i : ℕ), L ≤ i → δ.dpow i (f (Ainf.ξ e)) = 0) :
    ∃ g : PD p R L N →+* S, (∀ a, g (of L N a) = f a) ∧
      (dpJ p R L N).IsDPMorphism δ g := by
  obtain ⟨g,hg,hγ⟩ := lift_seq e δ hs kill f hξ vanish
  exact ⟨g,hg,isDPJ e δ hs hp hd g (by rwa [hg]) (fun i => by rw [hγ,hg])⟩

/-! Maps respecting generators -/

variable [FontaineBase p S] {L' N' : ℕ∞}
  {f : Ainf p R →+* Ainf p S} {g : PD p R L N →+* PD p S L' N'}

structure Over (f : Ainf p R →+* Ainf p S) (g : PD p R L N →+* PD p S L' N') : Prop where
  base (a) : g (of L N a) = of L' N' (f a)
  pdJ : (dpJ p R L N).IsDPMorphism (dpJ p S L' N') g

lemma lift_over (hn : N' ≤ N) (e : Cyclo p R)
    (hξ : of L' N' (f (Ainf.ξ e)) ∈ J p S L' N')
    (van : ∀ (i : ℕ), L ≤ i →
      (dpJ p S L' N').dpow i (of L' N' (f (Ainf.ξ e))) = 0) :
    ∃ g : PD p R L N →+* PD p S L' N', Over f g := by
  obtain ⟨g,hg,hδ⟩ := liftJ e _ (whole ..) (p_mem ..) (dpJ_p p S L' N')
    (fun _ h => (model L' N' (FontaineBase.root p S)).killed (hn.trans h))
    ((of L' N').comp f) hξ van
  exact ⟨g,hg,hδ⟩

lemma exists_over (hl : L' ≤ L) (hn : N' ≤ N) (e : Cyclo p R) (e' : Cyclo p S)
    (hξ : f (Ainf.ξ e) = Ainf.ξ e') :
    ∃ g : PD p R L N →+* PD p S L' N', Over f g := by
  refine lift_over hn e (by rw [hξ]; exact of_ξJ ..) (fun i hi => ?_)
  rw [hξ,dpJ_ξ,γ_vanish _ _ _ (hl.trans hi)]

namespace Over

lemma id : Over (RingHom.id _) (RingHom.id (PD p R L N)) where
  base _ := rfl
  pdJ := ⟨by rw [Ideal.map_id],fun _ _ => rfl⟩

variable {T : Type*} [CommRing T] [FontaineBase p T] {L'' N'' : ℕ∞}

lemma comp {f' : Ainf p S →+* Ainf p T} {g' : PD p S L' N' →+* PD p T L'' N''}
    (h' : Over f' g') (h : Over f g) : Over (f'.comp f) (g'.comp g) where
  base a := by rw [RingHom.comp_apply,h.base,h'.base,RingHom.comp_apply]
  pdJ := IsDPMorphism.comp _ h'.pdJ h.pdJ

lemma unique {f' g'} (h : Over f g) (h' : Over f' g')
    (he : ∀ a, f a = f' a) (x) : g x = g' x :=
  ext_dpJ (whole ..) h.pdJ h'.pdJ (fun _ => by rw [h.base,h'.base,he]) x

variable {e : Cyclo p R} {e' : Cyclo p S}

lemma gamma (h : Over f g) (hξ : f (Ainf.ξ e) = Ainf.ξ e') (i) :
    g (γ L N e i) = γ L' N' e' i := by
  rw [← dpJ_ξ, h.pdJ.map_dpow (of_ξJ ..), h.base, hξ, dpJ_ξ]

lemma divSeq (h : Over f g) (hξ : f (Ainf.ξ e) = Ainf.ξ e') :
    DivSeq.Over (seq L N e) (seq L' N' e') f g :=
  ⟨h.base,h.gamma hξ⟩

lemma filtered (h : Over f g) (hξ : f (Ainf.ξ e) = Ainf.ξ e')
    {x} (hx : x ∈ fil p R L N i) : g x ∈ fil p S L' N' i := by
  rw [mem_fil e] at hx
  rw [mem_fil e']
  exact (h.divSeq hξ).closed hx

lemma pd (h : Over f g) (hξ : f (Ainf.ξ e) = Ainf.ξ e') :
    (dp p R L N).IsDPMorphism (dp p S L' N') g where
  ideal_comp := Ideal.map_le_iff_le_comap.mpr (fun _ => h.filtered hξ)
  dpow_comp _ hx := by
    rw [dp_eq _ _ hx,dp_eq _ _ (h.filtered hξ hx), h.pdJ.map_dpow (fil_J _ _ _ _ hx)]

end Over

/-! Level changes -/

section

variable (hl : L' ≤ L) (hn : N' ≤ N)

include hl hn in
private lemma lower_exists :
    ∃ g : PD p R L N →+* PD p R L' N', Over (RingHom.id _) g :=
  exists_over hl hn (FontaineBase.root p R) _ rfl

def lower : PD p R L N →+* PD p R L' N' :=
  (lower_exists hl hn).choose

lemma lower_over : Over (RingHom.id (Ainf p R)) (lower hl hn) :=
  (lower_exists hl hn).choose_spec

lemma lower_of (a : Ainf p R) : lower hl hn (of L N a) = of L' N' a :=
  (lower_over hl hn).base a

lemma lower_γ (e : Cyclo p R) (i) :
    lower hl hn (γ L N e i) = γ L' N' e i :=
  (lower_over hl hn).gamma rfl i

lemma lower_sends (e : Cyclo p R) :
    (seq L N e).Sends (seq L' N' e) (lower hl hn) :=
  ⟨lower_of hl hn,lower_γ hl hn e⟩

lemma lower_self (x : PD p R L N) : lower le_rfl le_rfl x = x :=
  (lower_over ..).unique Over.id (fun _ => rfl) x

lemma lower_lower {L'' N''} (hl' : L'' ≤ L') (hn' : N'' ≤ N') (x : PD p R L N) :
    lower hl' hn' (lower hl hn x) = lower (hl'.trans hl) (hn'.trans hn) x :=
  ((lower_over hl' hn').comp (lower_over hl hn)).unique (lower_over ..) (fun _ => rfl) x

lemma lower_fil {x} (hx : x ∈ fil p R L N i) :
    lower hl hn x ∈ fil p R L' N' i :=
  (lower_over hl hn).filtered (e:=FontaineBase.root p R) rfl hx

lemma lower_dp :
    (dp p R L N).IsDPMorphism (dp p R L' N') (lower hl hn) :=
  (lower_over hl hn).pd (e:=FontaineBase.root p R) rfl

lemma lower_dpJ :
    (dpJ p R L N).IsDPMorphism (dpJ p R L' N') (lower hl hn) :=
  (lower_over hl hn).pdJ

lemma lower_surj :
    Function.Surjective (lower hl hn (p:=p) (R:=R)) :=
  (model ..).surj (model ..) (lower_sends hl hn (FontaineBase.root p R))

lemma lower_surj_fil {y} (hy : y ∈ fil p R L' N' i) :
    ∃ x ∈ fil p R L N i, lower hl hn x = y := by
  simp only [mem_fil (FontaineBase.root p R)] at hy ⊢
  exact (model ..).lift_closed (model ..) (lower_sends ..) hy

lemma ker_len {k : ℕ} (hk : (k : ℕ∞) ≤ L) (x : PD p R L N) :
    lower hk le_rfl x = 0 ↔ x ∈ fil p R L N k := by
  rw [mem_fil (FontaineBase.root p R)]
  exact (model ..).ker_len (model ..) (lower_sends ..) x

lemma ker_exp {k : ℕ} (hk : (k : ℕ∞) ≤ N) (x : PD p R L N) :
    lower le_rfl hk x = 0 ↔ (p : PD p R L N)^k ∣ x :=
  (model ..).ker_exp (model ..) (lower_sends _ _ (FontaineBase.root p R)) x

lemma lower_len_fil (hi : (i : ℕ∞) ≤ L') (x : PD p R L N) :
    lower hl le_rfl x ∈ fil p R L' N i ↔ x ∈ fil p R L N i := by
  rw [← ker_len hi,lower_lower,ker_len]

end

/-! Functoriality -/

section

variable (p L N) (f₀ : R →+* S)

private lemma map_exists :
    ∃ g : PD p R L N →+* PD p S L N, Over (Ainf.map p f₀) g :=
  exists_over le_rfl le_rfl (FontaineBase.root p R) _ (Ainf.map_ξ ..)

def map : PD p R L N →+* PD p S L N :=
  (map_exists p L N f₀).choose

lemma map_over : Over (Ainf.map p f₀) (map p L N f₀) :=
  (map_exists p L N f₀).choose_spec

lemma map_of (a) : map p L N f₀ (of L N a) = of L N (Ainf.map p f₀ a) :=
  (map_over ..).base a

lemma map_γ (e : Cyclo p R) (i) :
    map p L N f₀ (γ L N e i) = γ L N (e.map f₀) i :=
  (map_over ..).gamma (Ainf.map_ξ ..) i

lemma map_dp : (dp p R L N).IsDPMorphism (dp p S L N) (map p L N f₀) :=
  (map_over ..).pd (Ainf.map_ξ (FontaineBase.root p R) f₀)

lemma map_dpJ : (dpJ p R L N).IsDPMorphism (dpJ p S L N) (map p L N f₀) :=
  (map_over ..).pdJ

variable {p L N}

lemma map_fil {x} (hx : x ∈ fil p R L N i) :
    map p L N f₀ x ∈ fil p S L N i :=
  (map_over ..).filtered (Ainf.map_ξ (FontaineBase.root p R) f₀) hx

lemma map_id (x : PD p R L N) : map p L N (RingHom.id _) x = x :=
  (map_over ..).unique Over.id Ainf.map_id x

lemma lower_map (hl : L' ≤ L) (hn : N' ≤ N) (x) :
    lower hl hn (map p L N f₀ x) = map p L' N' f₀ (lower hl hn x) :=
  ((lower_over hl hn).comp (map_over p L N f₀)).unique
    ((map_over p L' N' f₀).comp (lower_over hl hn)) (fun _ => rfl) x

end

lemma map_comp {T : Type*} [CommRing T] [FontaineBase p T]
    (g : S →+* T) (f : R →+* S) (x : PD p R L N) :
    map p L N (g.comp f) x = map p L N g (map p L N f x) :=
  (map_over ..).unique ((map_over ..).comp (map_over ..)) (Ainf.map_comp g f) x

lemma map_iso (f : R →+* S) (hb : Function.Bijective (Ainf.map p f)) :
    Function.Bijective (map p L N f) ∧
    ∀ i x, map p L N f x ∈ fil p S L N i ↔ x ∈ fil p R L N i := by
  let e := FontaineBase.root p R
  simp only [mem_fil e, mem_fil (e.map f)]
  exact DivSeq.Over.iso (model ..) (model ..)
    ((map_over ..).divSeq (Ainf.map_ξ e f)) (Ainf.map_ξ ..) hb

/-! Frobenius -/

lemma φξ_dvd (L N) (e : Cyclo p R) :
    (p : PD p R L N) ∣ of L N (Ainf.φ (Ainf.ξ e)) := by
  have h := map_dvd (of L N) (Ainf.φ_mod (Ainf.ξ e))
  rw [map_natCast,map_sub,map_pow] at h
  have fac : (p : PD p R L N) ∣ (p.factorial : PD p R L N) :=
    Nat.cast_dvd_cast (Nat.dvd_factorial (Fact.out (p:=p.Prime)).pos le_rfl)
  rw [← γ_fac] at h
  simpa using dvd_add h (dvd_mul_of_dvd_left fac (γ L N e p))

private lemma phi_exists :
    ∃ g : PD p R ⊤ N →+* PD p R ⊤ N, Over Ainf.φ.toRingHom g :=
  lift_over le_rfl (FontaineBase.root p R)
    (Ideal.mem_of_dvd _ (φξ_dvd ..) (p_mem ..)) (by simp)

def φ : PD p R ⊤ N →+* PD p R ⊤ N := phi_exists.choose

lemma φ_over : Over Ainf.φ.toRingHom (φ (p:=p) (R:=R) (N:=N)) := phi_exists.choose_spec

lemma φ_of (a : Ainf p R) : φ (of ⊤ N a) = of ⊤ N (Ainf.φ a) :=
  φ_over.base a

lemma φ_dpJ : (dpJ p R ⊤ N).IsDPMorphism (dpJ p R ⊤ N) φ :=
  φ_over.pdJ

lemma φ_map (f : R →+* S) (x : PD p R ⊤ N) :
    φ (map p ⊤ N f x) = map p ⊤ N f (φ x) :=
  (φ_over.comp (map_over ..)).unique ((map_over ..).comp φ_over) (Ainf.φ_map f) x

lemma lower_φ (hn : N' ≤ N) (x : PD p R ⊤ N) :
    lower le_rfl hn (φ x) = φ (lower le_rfl hn x) :=
  ((lower_over le_rfl hn).comp φ_over).unique
    (φ_over.comp (lower_over le_rfl hn)) (fun _ => rfl) x

lemma φ_injective : Function.Injective (φ (p:=p) (R:=R) (N:=⊤)) :=
  (model ⊤ ⊤ (FontaineBase.root p R)).frob_injective φ Ainf.φ φ_of
    (fun a => PA.rev (Ainf.φ_mod a))

lemma dpJ_dvd {x} (hx : x ∈ J p R L N) {k : ℕ} (hd : (p : PD p R L N)^k ∣ x)
    (hi : i ≠ 0) :
    (p : PD p R L N)^k ∣ (dpJ p R L N).dpow i x :=
  (init p R L N).powers.dp_dvd hx hd hi

lemma φ_γ_dvd (e : Cyclo p R) (hi : i ≠ 0) :
    (p : PD p R ⊤ N) ∣ φ (γ ⊤ N e i) := by
  rw [← dpJ_ξ, φ_dpJ.map_dpow (of_ξJ ..), φ_of, ← pow_one (p : PD p R ⊤ N)]
  exact dpJ_dvd (Ideal.mem_of_dvd _ (φξ_dvd ..) (p_mem ..))
    (by rw [pow_one]; exact φξ_dvd ..) hi

lemma φ_dvd {x} (hx : x ∈ J p R ⊤ N) :
    (p : PD p R ⊤ N) ∣ φ x := by
  rw [mem_J (FontaineBase.root p R)] at hx
  obtain ⟨y,hy,h⟩ := DivSeq.mem_near _ |>.mp hx
  have := DivSeq.map_congr φ h
  rw [pow_one] at this
  rw [← sub_add_cancel (φ x) (φ y)]
  refine dvd_add this ?_
  clear hx h this
  induction hy using DivSeq.band_induction with
  | zero => rw [map_zero]; exact dvd_zero _
  | add _ _ _ _ hx hy => rw [map_add]; exact dvd_add hx hy
  | term j hj _ a =>
    rw [term,map_mul]
    exact dvd_mul_of_dvd_right (φ_γ_dvd _ (Nat.ne_zero_of_lt hj)) _

lemma dvd_pow {x} (hx : x ∈ J p R L N) :
    (p : PD p R L N) ∣ x^p := by
  rw [← (dpJ p R L N).factorial_mul_dpow_eq_pow hx]
  exact dvd_mul_of_dvd_left (Nat.cast_dvd_cast
    (Nat.dvd_factorial (Fact.out (p:=p.Prime)).pos le_rfl)) _

lemma approx (x : PD p R L N) :
    ∃ a, x - of L N a ∈ fil p R L N 1 := by
  simpa only [γ_zero,mul_one] using step (FontaineBase.root p R) (mem_zero x)

lemma pow_congr {x y} (h : x-y ∈ J p R L N) : (p : PD p R L N) ∣ x^p-y^p := by
  rw [← sub_add_cancel x y]
  apply (Fact.out (p:=p.Prime)).dvd_add_pow_sub_pow_of_dvd
  · exact dvd_pow h
  · exact dvd_mul_right _ _

lemma φ_mod (x : PD p R ⊤ N) : (p : PD p R ⊤ N) ∣ φ x - x^p := by
  obtain ⟨a,ha⟩ := approx x
  have h := fil_J _ _ _ _ ha
  have hφ := φ_dvd h
  rw [map_sub,φ_of] at hφ
  exact PA.tri hφ (PA.tri (by
    have hm := map_dvd (of ⊤ N) (Ainf.φ_mod a)
    rwa [map_natCast,map_sub,map_pow] at hm) (PA.rev (pow_congr h)))

end PD
end
end OAI.NumberTheory.Transcendence.Deep

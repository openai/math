module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Audio
public import OAI.NumberTheory.Langlands.LatticeModifications.Stand.BoxShape
public import OAI.NumberTheory.Langlands.LatticeModifications.BoxesTrack

/-!
# Price board and plain roles
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role

open CategoryTheory.Langlands

set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}
variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {P : Reserve} {v : Viewport U} [Serre.Available.{u}]

open Crystal

variable (X : Role U r) (b : Audio f C P v) (N : Stand r.v Z)

def surface (s : Tint) : Surface (U.Sky X.sites) ((X.aerial b).Pic v) :=
  (X.sales b s).book.surface

lemma surface_zero :
    X.surface b 0 = ((X.real b).book (X.valid_real b) v).book.surface := by
  unfold surface
  rw [X.sales_zero]
  rfl

def board (s : Tint) (z : S.Pegboard Z → ℝ) (h : ℝ) :=
  N.ask r X.A v (X.surface b s) z h

abbrev jobs (v : Viewport U) (N : Stand r.v Z) := N.jobs r X.A v.width

def Supplied (s : Tint) (T : Set (Σ i, X.sites i)) (h : ℝ) (a : (X.aerial b).Pic v) :=
  (X.play b s).Supplied (X.play_valid b s) v T h a

def Sold (s : Tint) (T : Set (Σ i, X.sites i)) (h : ℝ) (a : (X.aerial b).Pic v) :=
  (X.play b s).Sold (X.play_valid b s) v T h a

def Rich :=
  ∀ z ∈ wing N.cone, ∀ s, (X.surface b s).Rich (N.sky r X.A v z)

structure Ready : Prop where
  rich : X.Rich b N
  outline (s) : Outline (wing N.cone) (X.board b N s)

def Opened :=
  SoftCap (wing N.cone) (X.board b N 0) (X.rate * N.area)

variable {X b N} {z : S.Pegboard Z → ℝ}

lemma Rich.sold (h : X.Rich b N) (hz : z ∈ wing N.cone) (s t) :
    X.Sold b s (X.jobs v N z) t (X.board b N s z t) :=
  (h z hz s).forms (.const (Stand.sky_open ..) t)

lemma Rich.track (h : X.Rich b N) (hz : z ∈ wing N.cone) (s) :
    Track (X.board b N s z) :=
  (X.surface b s).track (D := N.sky _ _ _ z)
    (fun t => (h _ hz s).forms (.const (Stand.sky_open ..) t))

lemma Rich.declines (h : X.Rich b N) (s) :
    Declines (wing N.cone) (X.board b N s) :=
  Stand.declines fun z hz => h z hz s

lemma Ready.track (h : X.Ready b N) (hz : z ∈ wing N.cone) (s) :
    Track (X.board b N s z) :=
  h.rich.track hz s

lemma Opened.upper (h : X.Opened b N) (g : X.Ready b N) :
    N.Upper r X.A v ((X.real b).book (X.valid_real b) v).book.surface := by
  have ho := g.outline 0
  have hh : N.Upper r X.A v (X.surface b 0) :=
    Stand.Upper.of_core (fun z hz => g.rich z (N.goodCone.toWing hz) _)
      ((ho.restrict (fun _ => N.goodCone.toWing)).gate)
      (fun z hz => h z (N.goodCone.toWing hz))
  exact X.surface_zero b ▸ hh

lemma rich_of_core [U.CI] (h : ∀ z ∈ N.cone, ∀ s t, ∃ a, X.Supplied b s (X.jobs v N z) t a) :
    X.Rich b N := by
  intro z hz s
  obtain ⟨x, hx, -, hx'⟩ := N.goodCone.between hz one_pos zero_lt_one
  exact (OrderSheet.rich_of_covers (B := (X.sales b s).book)
    (D := N.sky _ _ _ x) (h x hx s)).subset (N.sky_anti _ _ _ (by simpa using hx'))

lemma ready_of_chord (g : X.Rich b N)
    (h : ∀ x ∈ N.cone, ∀ y ∈ N.cone,
      ∀ s a d, 0 < a → 0 < d → a+d=1 → ∀ u w,
        X.board b N s (a • x + d • y) (a*u+d*w) ≤ X.board b N s x u ⊔ X.board b N s y w) :
    X.Ready b N := by
  refine ⟨g, fun s => Outline.winged ⟨(g.declines s).restrict (fun _ => N.goodCone.toWing),
    fun l => ?_⟩ N.goodCone (g.declines s)⟩
  constructor
  · intro z u t hz ht ht' hu
    rcases ht'.eq_or_lt with rfl | ht'
    · simpa using hu
    apply (g.declines s).le_of_limit (N.goodCone.toWing (N.goodCone.smul_mem ht hz))
      (t := ((show Tendsto (fun a => a) (𝓝[<] t) (𝓝 t) from nhdsWithin_le_nhds).mul_const u))
    filter_upwards [Ioo_mem_nhdsLT ht] with a ha
    have h1 : 0 < 1-a := sub_pos.mpr (ha.2.trans ht')
    have hy := N.goodCone.smul_mem (div_pos (sub_pos.mpr ha.2) h1) hz
    specialize h z hz _ hy s a _ ha.1 h1 (by ring) u 0
    rw [smul_smul, mul_div_cancel₀ _ h1.ne', ← add_smul, add_sub_cancel,
      mul_zero, add_zero, (g.declines s).zero (N.goodCone.toWing hy), sup_bot_eq] at h
    exact h.trans hu
  · intro x y u w a d hx hy hu hw ha hd e
    rcases ha.eq_or_lt with rfl | ha
    · simp [show d = 1 from (zero_add _).symm.trans e, hw]
    rcases hd.eq_or_lt with rfl | hd
    · simp [show a = 1 from (add_zero _).symm.trans e, hu]
    exact (h x hx y hy s a d ha hd e u w).trans (sup_le hu hw)

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role

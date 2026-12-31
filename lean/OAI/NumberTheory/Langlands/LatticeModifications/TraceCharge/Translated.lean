module

public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Journal
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Glossary
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedTransfer
import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Agrees
import OAI.NumberTheory.Langlands.LatticeModifications.BoundedAction
import OAI.NumberTheory.Langlands.LatticeModifications.Hecke

/-!
# Period at the standard peg, after translation

In `Stamp` readings we evaluate the period of a bounded cycle on an inverse-translated center
(sheet). Here we relate this to evaluating the period on the original center of the
**translated cycle**, pushed forward at a new bound. In particular the latter period is
zero at shifts out of range, not a formal zero arising from an absence of sheets.

We exploit already available scalar identities, rather than moving cycles on slice
charts. Probe the coefficients over individual pegs by using, as the marking
representation, all functions on left cosets modulo the unit subgroup. Then the
MarkCH translation relation transports individual period readings.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

open AG AG.Space Wall

set_option autoImplicit false

namespace CosetProbe

/-! Elementary setup for a group and a subgroup. -/

section

variable {L : Type*} [Group L] (K : Subgroup L)

def shift : L →* Module.End ℂ (L ⧸ K → ℂ) where
  toFun j := {
    toFun f q := f (j⁻¹ • q)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl
  }
  map_one' := by
    ext f q
    change f ((1 : L)⁻¹ • q) = f q
    rw [inv_one, one_smul]
  map_mul' i j := by
    ext f q
    change f ((i * j)⁻¹ • q) = f (j⁻¹ • i⁻¹ • q)
    rw [mul_inv_rev, mul_smul]

def atOne : (L ⧸ K → ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.proj ((1 : L) : L ⧸ K)

lemma invariant (j : L) (hj : j ∈ K) (f : L ⧸ K → ℂ) :
    atOne K (shift K j f) = atOne K f := by
  change f ↑(j⁻¹ * 1) = f ↑(1 : L)
  apply congrArg
  rw [QuotientGroup.eq, mul_one, mul_one, inv_inv]
  exact hj

open scoped Classical in
def delta : L ⧸ K → ℂ :=
  fun q => if q = ((1 : L) : L ⧸ K) then 1 else 0

open scoped Classical in
lemma delta_shift (j : L) :
    atOne K (shift K j (delta K)) = if j ∈ K then 1 else 0 := by
  change delta K ↑(j⁻¹ * 1) = _
  simp only [delta, QuotientGroup.eq, mul_one, inv_inv]

end

/-! Apply this over the marking group. -/

variable {G : Ground}
  [ChowBM G.k] [Biv (Space G.k)] [Good (pt G.k)]
  [AG.Orientation G.k] [FlatBasic G.k] [CycleAPI G.k] [ChowPointAPI G.k]
  [PostmarkAPI G.p G.k G.n G.E]
  [MarkProper G.p G.k G.n G.E]
  [MarkActionLaws G.p G.k G.n G.E]
  {a b : ℕ} {w : List (Step G.n G.E)}

local notation "K" => J.unit G.p G.k G.n G.σ
local notation "ρ" => shift K

def probe (m : Corr G.p G.k w []) (x : Op (bounded G.p G.k G.σ w a).toPt)
    (j : G.J) : ℂ :=
  MarkCH.hecke ρ (atOne K) (invariant K) <|
    MarkCH.act ρ m (MarkCH.inject ρ x (ρ j⁻¹ (delta K)))

variable (m : Corr G.p G.k w []) (x : Op (bounded G.p G.k G.σ w a).toPt)

lemma transport {j : G.J} (h : j.Allows a b) :
    probe m x j = probe m (x.post (bounded.translate w h) rfl) 1 := by
  unfold probe
  rw [← MarkCH.inject_translate ρ h x,
    ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, inv_one]

lemma pegged :
    Pegged (fun z : Pegs G a => z.weight (bounded.act m x)) (probe m x) := by
  classical
  have : Finite (Pegs G a) := PostmarkAPI.finite ..
  let := Fintype.ofFinite (Pegs G a)
  choose i hi using fun z : Pegs G a => PostmarkAPI.exists_seal z
  have eval (j : G.J) :
      probe m x j =
        ∑ z : Pegs G a, if z.Seal j⁻¹ then (z.weight (bounded.act m x) : ℂ) else 0 := by
    rw [probe, MarkCH.act_inject, MarkCH.hecke_inject _ _ _ _ _ i hi]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Module.End.mul_apply, ← map_mul, delta_shift]
    by_cases tie : z.Seal j⁻¹
    · rw [ite_eq_left tie, ite_eq_left ((hi z).iff.mp tie), Rat.smul_def, mul_one]
    · rw [ite_eq_right tie, ite_eq_right ((hi z).iff.not.mp tie), smul_zero]
  refine ⟨fun j off => ?_, fun j z tie => ?_⟩
  · rw [eval]
    exact Finset.sum_eq_zero fun _ _ => ite_eq_right fun tie => off tie.bounded
  · rw [eval, Finset.sum_eq_single_of_mem z (Finset.mem_univ _), ite_eq_left tie]
    exact fun _ _ ne => ite_eq_right fun tie' => ne (tie'.unique tie)

end CosetProbe

public section

open Rialto

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {g : Rise l Unit}
  {Q : (g.shape g.base).Center}

variable
  [ChowBM (l.roster Unit).k]
  [Biv (Space (l.roster Unit).k)]
  [Good (pt (l.roster Unit).k)]
  [AG.Orientation (l.roster Unit).k]
  [CycleAPI (l.roster Unit).k]
  [ChowPointAPI (l.roster Unit).k]
  [MarkProper (l.roster Unit).p (l.roster Unit).k (l.roster Unit).n (l.roster Unit).E]
  [MarkActionLaws (l.roster Unit).p (l.roster Unit).k (l.roster Unit).n (l.roster Unit).E]
  [ChainOrientation (l.roster Unit).p (l.roster Unit).k (l.roster Unit).n (l.roster Unit).E]
  [TileOrientation (l.roster Unit).p (l.roster Unit).k (l.roster Unit).n (l.roster Unit).E]
  [JetOrientation (l.roster Unit).p (l.roster Unit).k (l.roster Unit).n (l.roster Unit).E]
  [MarkerOrientation (l.roster Unit).p (l.roster Unit).k (l.roster Unit).n (l.roster Unit).E]

/-- In Edition.reading, the kernel also assembles the periods of translates, using
the **standard** peg (sealed to 1) at the new bound. -/
theorem Stamp.translated_period (gl : Q.Glossary)
    (t : Locker.Request Q) (valid : t.Valid) (stock : t.Package)
    {a : ℕ} {x : (g.shape g.base).Scroll () a} {n : ℤ} (hx : x.HasDegree n)
    {e} (he : e ≤ (plan g).dim)
    {r} (h : Stamp (subject t) x e r)
    {j : (l.roster Unit).J} {b : ℕ} (allows : j.Allows a b)
    {z : Peg l b} (tie : z.Seal 1)
    {u v : ℕ} {k : MarkRange (plan g).word b u v}
    (shoot : Q.Shoot (mount (subject t))) (w : shoot.Leaf k z) :
    r j = shoot.period w (x.post (bounded.translate _ allows) rfl) (coat (subject t) e) := by
  let := gl.flat
  let := gl.postmarks
  let m := Corr.transpose (created t ((plan g).dim - e))
  have hp := agrees gl t valid stock hx he (CosetProbe.pegged m x)
  rw [Stamp.unique shoot h hp, CosetProbe.transport m x allows]
  let y : (g.shape g.base).Scroll () b := x.post (bounded.translate _ allows) rfl
  have hy : y.HasDegree n := hx.post _
  have hz := agrees gl t valid stock hy he (CosetProbe.pegged m y)
  apply hz.period _ shoot w
  rwa [inv_one]

/-! Putting together the readings -/

open _root_.MeasureTheory

/-- Explicit evaluation of the density integrated in `note`, given any finite
marking sum as state. The integral kernels are calculated by sheet periods: stamping on
sheets where possible, or equivalently everywhere by translating cycles and using
the standard sheet after enlargement. -/
theorem voiced [WTProgram (l.roster Unit)] [ChartChow (l.roster Unit).k]
    (ed : Edition g) {r : Reservoir} (arm : Locker.Armoire g r) (gl : Q.Glossary)
    (t : Locker.Request Q) (valid : t.Valid) (shoot : Q.Shoot (mount (subject t)))
    (C : Canvas (l.setting Unit)) (α : State g C)
    {ι : Type} [Fintype ι] (b : ι → Item g C)
    (slot : ∀ e ≤ (plan g).dim, α e = joint C b e) :
    ∃ k : ι → (l.roster Unit).J → ℂ,
      (∀ d, (voice t C α).val d =
        ∑ i, ∫ j, (C.rep j (b i).u).val d * k i j ∂(l.roster Unit).toGround.Haar) ∧
      (∀ d i, Integrable (fun j => (C.rep j (b i).u).val d * k i j)
        (l.roster Unit).toGround.Haar) ∧
      (∀ i, Stamp (subject t) (b i).x (b i).e (k i)) ∧
      (∀ L : SlotLevel (plan g).word,
        ∃ (z : Peg l L.a), z.Seal 1 ∧ ∃ w : shoot.Leaf L.range z,
          w.Based 1 ∧ ∀ i j (h : J.Allows j (b i).depth L.a),
            k i j = shoot.period w ((b i).x.post (bounded.translate _ h) rfl)
              (coat (subject t) (b i).e)) := by
  obtain ⟨pkg, _⟩ := arm.salon t valid
  have stock : Nonempty t.Package := ⟨pkg⟩
  obtain ⟨k, h, v⟩ := journal C t valid stock b ed
  let := gl.postmarks
  refine ⟨k, ?_, ?_, h, ?_⟩
  · have eq : voice t C α = voice t C (joint C b) := by
      unfold voice
      refine Finset.sum_congr rfl fun e he => ?_
      rw [slot e (Finset.mem_Iic.mp he)]
    rw [eq]
    exact v
  · intro d i
    obtain ⟨k', h', v'⟩ := ed.reading t valid stock
      (b i).homogeneous.choose_spec (b i).inside
    rw [Stamp.unique shoot (h i) h']
    exact (v' C (b i).u d).1
  · intro L
    let z : Peg l L.a := Postmark.std ..
    have tie : z.Seal 1 := (PostmarkAPI.seal_std ..).mpr (Subgroup.one_mem _)
    obtain ⟨w, hw⟩ := shoot.leaf_exists (r := L.range) tie
    refine ⟨z, tie, w, hw, fun i j allow => ?_⟩
    exact (h i).translated_period gl t valid pkg (b i).homogeneous.choose_spec (b i).inside
      allow tie shoot w

lemma voiced_level {n : ℕ} {E : Type} (w : List (Step n E)) (a : ℕ) :
    ∃ L : SlotLevel w, L.a = a := by
  let t := 2 * (a + w.length) + 1
  let l := t + a + a
  let s := l + w.length + w.length
  have k : MarkRange w a t l := ⟨le_rfl, by simp [l]⟩
  have h : uAtlas.Room w l s := by simp [uAtlas.Room, s]
  exact ⟨⟨a, t, l, s, k, h⟩, rfl⟩

end

end OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.DeformAPI
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Reel
import OAI.NumberTheory.Langlands.LatticeModifications.LiftBox
import OAI.NumberTheory.Langlands.LatticeModifications.DataBox

/-!
# Analytic deformation and box interpolation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake

open MGL

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}
  {Z : Type} {t : Z → S.clock.Panel → StringTag p}

local notation "K" => Tilt p (Cp p)
local notation "A" => AinfC p
local notation "R" => FrameC p
local notation "J" => Tags.integralDepth p K
local notation "ι" => algebraMap A R

open Tags Profile

private lemma alike_mono {n : ℕ} {E : Type} {P : Profile n E}
    {D D' : Tags P A R} {x : D.Framed} {y : D'.Framed} {I I' : Ideal R}
    (h : Framed.Alike I x y) (le : I ≤ I') :
    Framed.Alike I' x y :=
  ⟨h.close.mono le, fun i => (h.lat i).mono le, fun i => (h.aux i).mono le⟩

local notation "B" => Fr.ideal p

private lemma alike_of_box {n : ℕ} {E : Type} {P : Profile n E}
    {D : Tags P A R} (ok : D.DepthOK B (p : ℝ))
    {x y : D.Framed} {d : P.BoxIdx → ℝ} (hd : Native (p : ℝ) d)
    (h : Framed.Box B d x y)
    {e} (le : ∀ i, e ≤ d i) :
    Framed.Alike (B e) x y :=
  ⟨h.close.symm.mono (ok.anti (le _)),
    fun i => (h.latFrame ok hd i).symm.mono (ok.anti (le _)),
    fun i => (h.auxFrame i).symm.mono (ok.anti (le _))⟩

variable {r : Subring (Z → FrameC p)} {o : Z} {d : Z → ℝ}

local notation "P₀" => QuakeShape.profile a false
local notation "D(" z ")" => tags (QuakeShape.play a l (t z)) false

private theorem canStretch
    (ok : (D(o)).BoxOK B (p : ℝ)) (ord : a.Ordinary)
    (ht : RegularTags r t o d) (hr : UniformRing r)
    (x : ∀ z, (D(z)).Framed)
    (alike : ∀ z, Framed.Alike (B (d z)) (x o) (x z))
    (data : VertexData.Lift (P := P₀) r (fun z => (x z).data))
    {L : ∀ z, (a.play l (t z)).Pair}
    (hL : ∀ z, (x z).string = (L z).string false) :
    CanStretch r o d L := by
  intro dc w e hs M₀ hbox
  rw [← hL o] at hbox
  obtain ⟨u, hu, hM⟩ := Framed.exists_perturb ok hs.native (x o) _ hbox

  let j : ℝ → Ideal A := fun b => (B b).comap ι
  have ej : j = J := funext fun _ => comap_depth _
  rw [show (fun b => (B b).comap ι) = J from ej] at hu
  choose g hg hg' hg'' using fun i : (P₀).SliceIdx =>
    hs.interp ((P₀).outIdx i.1) (u i) (hu i)

  let v (z) (i : (P₀).SliceIdx) := g i z
  have hv (z) : InBox j (w z) (v z) := by
    rw [ej]
    exact fun i => hg'' i z
  let y (z) := (x z).perturb B (v z)
  have ok' (z) : (D(z)).DepthOK B (p : ℝ) := framed_ok (a.play l (t z)) false
  have box (z) : Framed.Box B (w z) (x z) (y z) :=
    Framed.perturb_box (ok' z) (hs.native_w z) _ (hv z)

  have ydata : VertexData.Lift (P := P₀) r (fun z => (y z).data) := by
    have hy : (fun z => (y z).data) = (fun z => (x z).data.shift (v z)) :=
      funext fun z => Framed.perturb_data (ok' z) (hs.native_w z) _ (hv z)
    rw [hy]
    exact data.shift v hg'
  have yalike (z) : Framed.Alike (B (e z)) (y o) (y z) :=
    ((alike_of_box (ok' o) (hs.native_w o) (box o) (hs.cut_o z)).symm.trans
      (alike_mono (alike z) (ok.anti (hs.cut_d z)))).trans
      (alike_of_box (ok' z) (hs.native_w z) (box z) (hs.cut_w z))
  have hy : (y o).string = M₀.string false := by
    dsimp only [y]
    rw [show v o = u from funext hg]
    exact hM

  obtain ⟨M, he, hM'⟩ := extend_by_frames (a := a) (l := l) ht hr hs.deep (ord.concord ∅)
    (fun _ _ h => h.elim) y ydata (fun ⟨_, h⟩ => h.elim) yalike hy
  refine ⟨M, he, fun z => ?_⟩
  rw [← hL, ← hM']
  exact (box z).string (ok' z) (hs.native_w z)

private theorem deform_aux (ok : (D(o)).BoxOK B (p : ℝ))
    (hr : UniformRing r) (ht : RegularTags r t o d)
    {s : Set S.Leg} (h : a.Concord s)
    (fixed : ∀ z i, i ∈ s → t z (.inl i) = t o (.inl i))
    (L₀ : (a.play l (t o)).Pair) :
    ∃ L : ∀ z, (a.play l (t z)).Pair, ExtendsPair r o d L₀ L ∧
      (a.Ordinary → CanStretch r o d L) := by
  obtain ⟨x, hx⟩ := Framed.string_surjective (L₀.string false)
  have pos (z) : 0 < d z := by
    obtain ⟨_, hb, hb'⟩ := ht.deep
    exact hb.trans_le (hb' z)
  choose y hy using fun z => lift_framed (pos z) (ht.small z) x
  have center : y o = x := (hy o).self ok.toDepthOK (pos o)
  have alike (z) : Framed.Alike (B (d z)) (y o) (y z) := by
    rw [center]
    exact (hy z).toAlike
  have data : VertexData.Lift (P := P₀) r (fun z => (y z).data) := by
    have h : (fun z => ((y z).data : (P₀).VertexData A)) = fun _ => x.data :=
      funext fun z => (hy z).data
    rw [h]
    exact .const hr.const _

  obtain ⟨L, hL, hL'⟩ := extend_by_frames ht hr ht.deep h fixed y data
    (fun _ z => (hy z).data.trans (hy o).data.symm) alike (L₀ := L₀) (by rw [center, hx])
  exact ⟨L, hL, fun ord => canStretch ok ord ht hr y alike data hL'⟩

/-- The deformation law, assuming the Witt `BoxOK` property
(to be discharged by upstream `Tags.WittBox`). -/
theorem deformLaw_of_boxOK
    (ok : ∀ {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
      {p : Nat.Primes} {l : S.Scope p} (q : l.Quake),
      (q.tags false).BoxOK (Fr.ideal p) (p : ℝ)) :
    DeformLaw := by
  intro F _ _ S p l a Z r t o d s hr ht h
  exact deform_aux (ok (a.play l (t o))) hr ht h

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake

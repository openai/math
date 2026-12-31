module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Skylift.Display
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.SkyliftMul
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.ArrayMerge

/-! Label displays combined. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open Spindle Filter Topology
open scoped Ac

set_option autoImplicit false

variable {I : Type} {U : UFrame I}
variable {C : Ac.{0}} [Abel C] [Tensor C] [Measured C] [TensorMeasured C]
variable {D : Ac.{0}} [Abel D] [Tensor D] [Measured D]
variable {h : Hub U C D}
variable {κ : I → Type} [∀ i, Fintype (κ i)] [∀ i, LinearOrder (κ i)]

open ED Code Torsion Marker Matrix
open scoped Space

namespace Skylift

variable {X : I → C} {A : D} (s : Skylift h κ X A)
variable {n Λ : Type} (r : ∀ i, κ i → Λ) (T : Shifts Λ n)
variable (c : ∀ i, Glass n Λ (X i))

variable [Phases] [Division] [TorsionData] [Space D] [Fintype n]


/-- Tableau: solution after crossing, with global operator F. -/
structure Tableau (b : ∀ l, Bundle n (s.cell r l).obj) (F : Frames n A) : Prop where
  display l : s.Display r T c l (b l)
  coordinates : Coordinates F
  iso : ∀ p ≠ 0, ∀ t, (F p t).IsIso
  zero t : F 0 t = 0
  restrict l p t : (s.cell r l).incl ≫ₐ F p t = (b l).F p t ≫ₐ (s.cell r l).incl

variable {s r T c}

lemma Captures.tableau [Fintype Λ] (h : s.Captures r T c) :
    ∃ b F, s.Tableau r T c b F := by
  choose b hb using h.display
  choose v hv using fun l => (hb l).showpiece
  obtain ⟨F,c,i,z,r⟩ := ArrayMerge.frames (s.split r) (fun l => (b l).F)
    (fun l => (hv l).bundle.coordinates)
    (fun l _ hp => (hv l).bundle.iso hp) (fun l => (hv l).zero)
  exact ⟨b,F,hb,c,i,z,r⟩


variable {Z : D}

variable (s c) in
/-- Twisted global word certificate, at label l
(i.e. gauge extended globally from l). -/
def Bound (l p d u) (y : P → Mor Z A) :=
  ∃ v : P → Mor A A,
    (∀ t, s.Goes s (fun i => (c i).slide l 0 (along p 0 t)) (v t)) ∧
    (s.total (probes c p d u)).has (fun t => y t ≫ₐ v t)

variable (s T c) in
/-- Tested recovery of path. -/
def Tested (l p d) (y : P → Mor Z A) :=
  ∀ u, ∀ g ∈ code (d+deg (T l) p-1) u,
    s.Bound c l p d u (fun t => g t • y t)

lemma Display.bound {l b} (h : s.Display r T c l b) (p d u)
    (y : P → Mor Z (s.cell r l).obj) :
    s.Bound c l p d u (fun t => y t ≫ₐ (s.cell r l).incl) ↔
    (s.reels r c l p d u).has (fun t => y t ≫ₐ b.V (along p 0 t)) := by
  choose v gv ev using fun t => h.mount (along p 0 t)
  simp only [reels,Snap.has,good,←Mor.seq_apply,Mor.seq_assoc,←ev]
  constructor
  · rintro ⟨w,gw,hw⟩ x
    simp_rw [←show w = v from funext fun t => (gw t).unique (gv t),←Mor.seq_assoc]
    exact hw x
  · intro hy
    exact ⟨v,gv,fun x => by simp only [Mor.seq_assoc]; exact hy x⟩


lemma Display.tested {l b} (h : s.Display r T c l b)
    {p d} (hp : p ≠ 0) (hd : Awning.Up T p d)
    (y : P → Mor Z (s.cell r l).obj) :
    s.Tested T c l p d (fun t => y t ≫ₐ (s.cell r l).incl) ↔
      ∀ t, y t = y 0 ≫ₐ b.F p t := by
  obtain ⟨_,hv⟩ := h.showpiece
  let v t := b.V (along p 0 t)
  have v0 : v 0 = aid _ := by simp [v,along,h.start]
  have e x :
      (∀ t, y t x = b.F p t (y 0 x)) ↔
      ∀ t, v t (y t x) = Awning.orbit b p t (v 0 (y 0 x)) := by
    simp only [v0,Mor.aid_apply,Awning.orbit,Mor.seq_apply]
    exact forall_congr' fun t => ⟨fun h => congrArg (v t) h,fun h => (hv.bundle.v_iso _).monic h⟩
  simp only [Tested,←Space.smul_seq,h.bound, Snap.has]
  simp only [Space.smul_seq,Space.smul_apply,Mor.seq_apply]
  constructor
  · intro a t
    refine Mor.ext fun x => ?_
    rw [Mor.seq_apply]
    exact (e x).mpr ((hv.recover hp hd _).mpr (fun u g hg => a u g hg x)) t
  · intro a u g hg x
    exact (hv.recover hp hd _).mp ((e x).mp (fun t => by rw [a t,Mor.seq_apply])) u g hg


variable {b : ∀ l, Bundle n (s.cell r l).obj} {F : Frames n A}

lemma Tableau.read (h : s.Tableau r T c b F) (l)
    {p d} (hp : p ≠ 0) (hd : Awning.Up T p d)
    {y : P → Mor Z A} (hy : ∀ t, (y t).range ≤ s.cell r l) :
    s.Tested T c l p d y ↔ ∀ t, y t = y 0 ≫ₐ F p t := by
  choose z e using fun t => (s.cell r l).incl_monic.exists_lift (y t)
    (by rw [Sb.range_incl]; exact hy t)
  rw [←show (fun t => z t ≫ₐ (s.cell r l).incl) = y from funext e,
    (h.display l).tested hp hd]
  refine forall_congr' fun t => ?_
  dsimp only
  rw [Mor.seq_assoc,h.restrict,←Mor.seq_assoc,(s.cell r l).incl_monic.cancel]

/-- The path from one label that the test identifies. -/
lemma Tableau.ident (h : s.Tableau r T c b F) (l)
    {p d} (hp : p ≠ 0) (hd : Awning.Up T p d) :
    let y := fun t => (s.cell r l).incl ≫ₐ F p t
    (∀ t, (y t).range ≤ s.cell r l) ∧ y 0 = (s.cell r l).incl ∧ s.Tested T c l p d y := by
  intro y
  have hi t : (y t).range ≤ s.cell r l := by
    rw [show y t = _ from h.restrict ..]
    rintro _ ⟨x,rfl⟩; exact Sb.mem_iff.mpr ⟨_,(Mor.seq_apply ..).symm⟩
  have ez : y 0 = (s.cell r l).incl := by unfold y; rw [show F p 0 = aid _ from h.coordinates.norm hp,Mor.seq_aid]
  exact ⟨hi,ez,(h.read l hp hd hi).mpr fun t => by rw [ez]⟩

end Skylift

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

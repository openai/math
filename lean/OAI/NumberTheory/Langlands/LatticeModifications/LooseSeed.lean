module

public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.LoosePaint
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Patch

/-!
# Loose widths for seeds
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Hedge

open Supply Filter Topology

variable {I : Type} {M : Machine I} (H : Hedge M)

structure ReadyL (x : Aglet I) : Prop where
  usage : H.Using x.w
  supports : H.st.F.supports x.width
  current : ∀ᶠ i in H.st.U.f, H.st.F.supports (x.year i)
  tendsto : Tendsto x.year H.st.U.f (𝓝 x.width)

structure GrownL (x : Grain M.N) : Prop extends H.ReadyL x.ag where
  bound : ∃ c, ∀ᶠ i in H.st.U.f, (M.bench i).rank (x.aux i) ≤ c

theorem Grown.relax {H : Hedge M} {x} (h : H.Grown x) : H.GrownL x :=
  ⟨⟨h.usage,h.width.supports,h.width.current,h.width.tendsto⟩,h.bound⟩

structure PatchL (P : Aglet I → Prop) extends H.Patch P where
  addL {x y} : H.ReadyL x → H.Ready y → P x → P y → Aglet.Free H.st.U x y → P (x+y)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Hedge

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port

open _root_.CategoryTheory DG Emission PIT Supply Filter FullTest

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable (P : Port K T)

abbrev VL := {a // P.H.GrownL a}
abbrev ShotL (a b : P.VL) := Shoot P.M a.val b.val

structure EdgeL (a b : P.VL) where
  shoot : P.ShotL a b
  width : a.val.width ≤ b.val.width
  supports : ∀ᶠ i in P.U.f, (P.M.bench i).s.Supports (P.H.region i) (shoot.val i).arr

abbrev seedL : Graph := ⟨P.VL,P.EdgeL⟩

abbrev inclL : Graph.Map P.seed P.seedL :=
  ⟨fun a => ⟨a.val,a.property.relax⟩,fun e => ⟨e.shoot,e.width,e.supports⟩⟩

def contextL (i : P.VL) : Context P.M Idle :=
  ⟨P.bill.stamp,⟨i.val.box,⟨i.val.width,
    fun k => i.val.year k ⊔ (i.val.width + i.val.width - i.val.year k),0⟩⟩⟩

abbrev plateL (i : P.VL) (p : Sheet P.M.N Idle) :=
  (P.contextL i).sheet * p

def stampMXL {i j} (f : P.ShotL i j) (p) :
    MX P.M (P.plateL i p).box (P.plateL j p).box :=
  (f.mx.wl P.bill.stamp.batch).wr p.box

end OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

open PIT Supply Emission _root_.CategoryTheory DG

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable (P : Bonus.Port K T)

section
variable (π : (I → Tokens) → Prop)

def rollLL : Roll P.seedL (stock P π).PacketL P.heart.C where
  live i p := P.bill.edict.head.Live (P.plateL i p.val).tag ∧
    YearNN P.U (P.plateL i p.val).box
  obj i p := P.bill.reader.obj (P.plateL i p.val)
  map i {_ _} f := P.bill.reader.map _ _
    (((stock P π).bookL.rep f).wl (P.contextL i).sheet.box)
  stroke {_ _} e p := P.bill.reader.map _ _
    (P.stampMXL e.shoot p.val)

abbrev studioLL : Studio P.F := ⟨(stock P π).testL, P.heart, P.seedL, rollLL P π⟩

theorem restrictLL : (rollLL P π).pre P.inclL = rollL P π :=
  rfl

end

structure Gilt {i j} (f : P.EdgeL i j) : Prop where
  width : i.val.width = j.val.width
  foil : Foil P.U f.shoot.mx

abbrev StrokeSquare {i j k l} (f : P.EdgeL i j) (g : P.EdgeL k l)
    (d : P.EdgeL i k) (e : P.EdgeL j l) :=
  ∀ π, ∀ᶠ x in (stock P π).testL.high,
    (rollLL P π).stroke f x ≫ (rollLL P π).stroke e x =
    (rollLL P π).stroke d x ≫ (rollLL P π).stroke g x

structure Chords : Prop where
  finite (J E : Type) [Finite J] [Finite E] (v : J → P.VL) (s t : E → J)
      (f : ∀ e, P.EdgeL (v (s e)) (v (t e))) :
    ∃ (w : J → P.V), ∃ d : ∀ j, P.EdgeL (v j) (P.inclL.obj (w j)),
      (∀ j, Gilt P (d j)) ∧
      ∀ e, ∃ g : P.Edge (w (s e)) (w (t e)),
        StrokeSquare P (f e) (P.inclL.map g) (d (s e)) (d (t e))
  trim (q) (h : P.H.PatchL q) (i : P.VL) (r : q i.val.ag) :
    ∃ j : P.V, q j.val.ag ∧ ∃ f : P.EdgeL i (P.inclL.obj j), Gilt P f

structure PairLL (s : ℕ → ℕ) (π : (I → Tokens) → Prop) : Prop where
  pair : PairL P s π
  valid : (studioLL P π).Valid P.F.cone (P.F.light s)
  glint (i x) (h : (rollLL P π).live i x) :
    GlintL (stock P π).s P.bill.stamp.mark (P.plateL i x.val)
  fit (i x) (h : (rollLL P π).live i x) :
    (P.U.ranked _).ok (P.v.obj (P.plateL i x.val).box)
  forwards {i j} (f : P.EdgeL i j) (g : Gilt P f) (x) :
    (rollLL P π).live i x → (rollLL P π).live j x
  acts {i j} (f : P.EdgeL i j) (g : Gilt P f) (x)
    (h : (rollLL P π).live i x) (k : (rollLL P π).live j x) :
    Foil P.U (P.stampMXL f.shoot x.val) ∧
    IsIso ((rollLL P π).stroke f x)
  inside (i x) : (∀ c ∈ P.F, 0 < (i.val.width + x.val.tag.width) c) → (rollLL P π).live i x
  realize (J : Type) [Finite J] (i : J → P.VL) (y) (supp : P.F.supports y)
    (w : ∀ j, P.F.White ((i j).val.width + y)) :
    ∃ x : (stock P π).Packet, x.val.tag.width = y ∧ (stock P π).test.rank x = 1 ∧
      ∀ j, (rollLL P π).live (i j) (Stock.wider x)

class PaintLawLL : Prop where
  launch {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
    (P : Bonus.Port K T) {p s d} (h : P.x.Age P.U p s d P.F P.m) :
    Chords P ∧ ∀ π, (stock P π).Arsenal s → PairLL P s π

/-- A policy closed under union automatically admits addition in the wider patch. -/
theorem patchL {π} (e : (stock P π).Ideal)
    (p : Nonempty (P.H.Patch (fun x => π x.w))) :
    Nonempty (P.H.PatchL (fun x => π x.w)) :=
  ⟨p.some,fun _ _ v w _ => e.union v w⟩

variable {P} in
theorem Gilt.rank_eq {i j} {f : P.EdgeL i j} (h : Gilt P f) :
    rank P.M P.U i.val.box = rank P.M P.U j.val.box :=
  h.foil.rank_eq P.v.mask

end OAI.NumberTheory.Langlands.LatticeModifications.FullTest

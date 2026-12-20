/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Biscuit.Crust

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits

open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
set_option synthInstance.maxSize 4096

namespace Ink

variable [PlaceAPI] {z : Archive} {F : Cab z}

def OnTin (F : Cab z) {A : NSA.Obj.{0}} (x : z.Spect ⟶ᵢ A) :=
  ∀ i j, F.air.mix i = F.air.mix j → F.air.probe i = F.air.probe j → x i = x j

@[legal] lemma legal_onTin (F : Cab z) (A) :
    Legal (OnTin F (A:=A)) := by unfold OnTin; legal

lemma OnTin.free {A B : NSA.Obj.{0}} {x : z.Spect ⟶ᵢ A} (t : OnTin F x)
    {y : HP z.Spect B} (h : hpOrth F.air.mix y) (k : hpOrth F.air.probe y) :
    hpFree y x := by
  unfold OnTin at t
  standardize with h k t
  intro i a
  exact t _ _ (h.symm.free _ _) (k.symm.free _ _)

lemma OnTin.wing {A : NSA.Obj.{0}} {x : z.Spect ⟶ᵢ A} (t : OnTin F x) {m : ℕˢ} {h : m ∣ _} {i} :
    hpFree (F.air.wing i h) x :=
  t.free (F.air.orth_mix_wing ..) (F.air.orth_probe_wing ..)

lemma OnTin.float [Keeps z] (pas : F.PAS) (port : F.PortEnd)
    {x : Paint z.Spect} (t : OnTin F x) {s : Slot} (r : Ready s)
    {q : HParam} (n : NS q) {k} (l : Rig F s k) (a : Breeze F s x) :
    Floats z s (tack F s q k x) := by
  have d := TwoSize.dvd_cabin (m:=2) ⟨1,by standardize; rfl⟩ (by unfold Vol; push_cast; xtrop)
  obtain ⟨m,h⟩ := r.mid
  have : ∃ _ : HP (HFin 2) (fixed Bool), True := by
    standardize
    exact ⟨Classical.choice (Port.exists_port (by simp)), trivial⟩
  obtain ⟨b,_⟩ := this
  have p : Stock F s (F.air.wing (std 4) h.cabin) (hpSub (F.air.wing (std 5) d) b) :=
    ⟨h,F.air.orth_wing (by standardize; decide),
      (F.air.orth_wing (by standardize; decide)).sub_right _,
      (F.air.orth_wing (by standardize; decide)).sub_left _⟩
  exact p.floats pas port n l a t.wing
    (t.free ((F.air.orth_mix_wing ..).sub_right _) ((F.air.orth_probe_wing ..).sub_right _))

lemma tack_shell (F : Cab z) {q : HParam} (n : NS q) (k x) :
    Silhouette z (fun s => tack F s q k x) :=
  (Projected.mast F k).act ((Projected.swing F _ x).act (F.silhouette_lamp n))

/-- Setting at base units. -/
def wheat (F : Cab z) (s : Slot) (p : HParam) (k : Steps z)
    (x f : Paint z.Spect) (c : ℝˢ) :=
  tack F s p k x + (z.helm s).stripe f + (z.main.rampX s).scale (min 1 (max c 0))

@[legal] lemma legal_wheat (F : Cab z) : Legal (wheat F) := by unfold wheat; legal

/-- Discrepancy. -/
def scraps (F : Cab z) (p q : HParam) {m : ℕˢ} (s : Slot)
    (D : Rotor z.Spect m) (o : Orders z.Spect) (x f : Paint z.Spect) (c : ℝˢ) :=
  let X := wheat F s p D.k x f c
  let Y := tack F s q D.k x
  let B := D.gate F.torch s
  let C := D.sorted z s o
  (X.npair B - Y.npair B) - (X.npair C - Y.npair C)

@[legal] lemma legal_scraps (F : Cab z) :
    Legal (@scraps _ z F) := by unfold scraps; legal

def Glaze (z : Archive) {m : ℕˢ} (D : Rotor z.Spect m)
    (o : Orders z.Spect) (f : Paint z.Spect) :=
  Printable z.main.G f ∧ (∀ i, |f i| ≤ 1) ∧ D.ordered o f

omit [PlaceAPI] in
@[legal] lemma legal_glaze (z : Archive) : Legal (@Glaze z) := by unfold Glaze; legal

variable {p q : HParam} {s : Slot}
  {m : ℕˢ} {D : Rotor z.Spect m} {o : Orders z.Spect} {x f w : Paint z.Spect}

lemma Glaze.shell (F : Cab z) (g : Glaze z D o f) (n : NS p) (k x c) :
    Silhouette z (fun s => wheat F s p k x f c) :=
  ((tack_shell F n k x).add (.stripe g.1 g.2.1)).add
    ((Silhouette.ramp z).scale (by xtrop only))

omit [PlaceAPI] in
private lemma press_add {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj} {X Y Z : V.Flag}
    (d : X.nd Y ≼ 1) (b : Z.box 1) : (X+Z).nd Y ≼ 1 := by
  have e : (X+Z).nd X ^ 2 = Z.nnorm ^ 2 := by
    simp only [Flag.nd, Flag.unitPt_add,Flag.nnorm]
    flat X.unitPt Z.unitPt; cash
  have m := b.nnorm G.mod_one (by norm_num)
  rw [Scale.res_one] at m
  xtrop only [e,d,m,(X+Z).nd_triangle X Y]

lemma scarce [Keeps z] (pas : F.PAS) (port : F.PortEnd)
    (r : Rated z s D)
    (k : Rig F s D.k) (t : Breeze F s x) (a : OnTin F x)
    (aw : OnTin F w) (u : hpFree D.strip w) (e : Agree s D.k x w)
    (n : NS p) (n' : NS q)
    (o' : hpFree D.strip o) (g : Glaze z D o f) (c) :
    scraps F p q s D o x f c ≺ 1 := by
  have l {p} (h : NS p) := tack_cargo port r.ready h k t e aw.wing
    (a.float pas port r.ready h k t) o
  apply r.quota o' (fun p _ => spool_per u p) _ (l n')
  · apply press_add (press_add (tack_bound pas r.ready.2.1 n n' t t _) _)
    · exact ((z.main.rampX_box s).scale _).mono (by xtrop only)
    exact ((z.wire (live k.good)).stripe g.1).box (z.wire (live k.good)) g.2.1
  · exact ((l n).stripe r.ready g.1 g.2.1 (by xtrop only) g.2.2).ramp r.ready (by xtrop only)

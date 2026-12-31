module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Entrance
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Button
import OAI.NumberTheory.Langlands.LatticeModifications.LiftBox

/-!
# Satellite shear in a season

Generic variant of Button allowing arbitrary Witt coordinates, and
its restriction to a season at the dial scales.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC

open Scene Shape Profile

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}

section

variable {Q Q' : Osc F} {C : Scene S F} {d : S.Depths}

def Swell (Q : Osc F) (d : S.Depths) (z : S.Rung → Q.W) : Prop :=
  ∀ r, z r ∈ Q.bracket (d.rung r)

namespace Swell

variable {z z' : S.Rung → Q.W}

lemma of_button {v : S.Rung → Q.ball} (h : d.Button v) :
    Swell Q d (WittVector.teichmuller R.p ∘ v) :=
  fun r => Q.teich_mem_bracket.mpr (h r)

lemma add (h : Swell Q d z) (h' : Swell Q d z') : Swell Q d (z+z') :=
  fun r => add_mem (h r) (h' r)

lemma sub (h : Swell Q d z) (h' : Swell Q d z') : Swell Q d (z-z') :=
  fun r => sub_mem (h r) (h' r)

lemma mono {e : S.Depths} (h : Swell Q d z) (hle : e ≤ d) : Swell Q e z :=
  fun r => Q.bracket_anti (hle _ _) (h r)

lemma map (h : Swell Q d z) (g : Osc.Hom Q Q') : Swell Q' d (g.w ∘ z) :=
  fun r => g.w_bracket _ (h r)

lemma near (h : Swell Q d z) (x : S.Matrices Q.W) : Matrices.Near Q d x (x * shear z) := by
  intro i
  rw [mul_shear]
  refine VertexData.box_shift (fun r => ?_)
  simpa only [Depths.rung_toRung] using h (toRung ⟨i,r⟩)

end Swell

def slide (x : C.Tune Q) (z : S.Rung → Q.W) : C.Tune Q :=
  x.move (x.data * shear z)

lemma slide_button (x : C.Tune Q) (z : S.Rung → Q.ball) :
    slide x (WittVector.teichmuller R.p ∘ z) = x.button z := rfl

variable (x : C.Tune Q) {z z' : S.Rung → Q.W}

lemma slide_near (hd : d.Native) (h : Swell Q d z) :
    Tune.Near d x (slide x z) := (Tune.move_spec hd (h.near _)).1

lemma slide_data (hd : d.Native) (h : Swell Q d z) :
    (slide x z).data = x.data * shear z := (Tune.move_spec hd (h.near _)).2

lemma slide_map (hd : d.Native) (h : Swell Q d z) (g : Osc.Hom Q Q') :
    (slide x z).map g = slide (x.map g) (g.w ∘ z) := by
  rw [slide, Tune.map_move hd (h.near _) g, map_mul, map_shear]; rfl

lemma slide_slide (hd : d.Native) (h : Swell Q d z) (h' : Swell Q d z') :
    slide (slide x z) z' = slide x (z + z') := by
  apply ((slide_near x hd (h.add h')).symm.trans ((slide_near x hd h).trans
    (slide_near _ hd h'))).symm.ext hd
  rw [slide_data _ hd h', slide_data _ hd h, slide_data _ hd (h.add h'), shear_add, mul_assoc]

lemma slide_slot (z : S.Rung → Q.W) (i) :
    slide x z i = (x i).perturb Q.depth (fun j => z (toRung ⟨i,j⟩)) := by
  rw [slide,Tune.move,mul_shear]; rfl

def ply (y : C.Framed) (v : S.Rung → F.W) : C.Framed :=
  (slide (Tune.ofFramed y) v).toFramed

end

/-- Coordinates indexed by the active triangular entries. -/
abbrev Cable (S : Shape R) (F : FieldOver R.toGround) := S.Rung → F.W

def panel (r : S.Rung) : S.Panel :=
  let i := rungEquiv.symm r
  ⟨i.1,i.2.1⟩

lemma panel_rung (i) : panel (S := S) (toRung i) = ⟨i.1,i.2.1⟩ := by
  change panel (rungEquiv i) = _
  rw [panel,Equiv.symm_apply_apply]

variable {f : Fan S} {T : Trait S} {N : Precision S}

def weight (f : Fan S) (r : S.Rung) : ℕ := f.b (panel r)

lemma weight_pos (r : S.Rung) : 0 < weight f r := (f.b _).pos

lemma rung_time (f : Fan S) (s : ℝ) (r : S.Rung) :
    (f.depths s).rung r = (weight f r) * (s / f.W) := rfl

variable (e : Season f F)

abbrev gate := f.depths e.start

def tick (r : S.Rung) := e.factor (panel r).1 (panel r).2

def scale (q : Cable S F) : Cable S F :=
  fun r => WittVector.teichmuller R.p (tick e r) * q r

/-- Satellite of a central frame. -/
def sat (x : e.C.Framed) (q : Cable S F) :=
  ply x (scale e q)

lemma sat_turn (x : e.C.Framed) (q : Cable S F) :
    sat e x q = e.turn x (fun i j => q (toRung ⟨i,j⟩)) := by
  funext i
  change slide (Tune.ofFramed x) (scale _ _) i =
    Tags.Framed.perturb _ _ _
  rw [slide_slot]
  apply congrArg (Tags.Framed.perturb _ _)
  funext j
  rw [scale,tick,panel_rung]
  rfl

def zeroeth (q : Cable S F) (r) := WittVector.constantCoeff (q r)

variable {e} (h : e.Active T N)

include h

lemma gate_native : (gate e).Native := f.depths_native h.start_pos

lemma norm_tick (r : S.Rung) : ‖tick e r‖ = Real.exp (-(gate e).rung r) :=
  (h.dial _).norm _

lemma swell_scale (q : Cable S F) : Swell F.osc (gate e) (scale e q) :=
  fun r => Ideal.mul_mem_right _ _ (F.osc.teich_mem_bracket.mpr (norm_tick h r).le)

lemma sat_fits (x : e.C.Framed) (q : Cable S F) : e.Fits x.strings (sat e x q).strings := by
  rw [sat_turn]
  exact h.fits_turn _ _

lemma sat_link (x : e.C.Framed) (q : Cable S F) {s} (hs : 0 ≤ s) (hs' : s ≤ e.radius) :
    f.Link e.C (e.start + s) x.strings (sat e x q).strings ↔
      (f.depths s).Button (zeroeth q) := by
  rw [sat_turn,h.short_turn _ _ hs hs']
  rw [Depths.Button, (bijective_toRung (S:=S)).2.forall]
  simp only [Sigma.forall, Depths.rung_toRung]
  simp_rw [fun i j => f.depths_out s ⟨i,j⟩]
  rfl

omit h

def BoxReady (C : Scene S F) : Prop :=
  ∀ i, (C.tags i).BoxOK F.depth R.p

lemma exists_ply {C : Scene S F} (hc : BoxReady C)
    {d : S.Depths} (hd : d.Native) (x : C.Framed)
    {y : C.Strings} (hy : C.Near d x.strings y) :
    ∃ z, Swell F.osc d z ∧ (ply x z).strings = y := by
  choose z hz ze using fun i => (x i).exists_perturb (hc i) (hd i) _ (hy i)
  let v : Cable S F := fun r => z (rungEquiv.symm r).1 (rungEquiv.symm r).2
  have he (i j) : v (toRung ⟨i,j⟩) = z i j := by
    change v (rungEquiv ⟨i,j⟩) = _
    dsimp only [v]
    rw [Equiv.symm_apply_apply]
  refine ⟨v, ?_, ?_⟩
  · intro r
    obtain ⟨⟨i,j⟩,rfl⟩ := bijective_toRung.2 r
    rw [he, Depths.rung_toRung, ← Osc.comap_depth]
    exact hz i j
  · funext i
    change (slide (Tune.ofFramed x) v i).string = _
    rw [slide_slot, show (fun j => v (toRung ⟨i,j⟩)) = z i from funext (he i)]
    exact ze i

lemma exists_ply_unit {C : Scene S F} (hc : BoxReady C)
    {d : S.Depths} (hd : d.Native) (x : C.Framed)
    {y : C.Strings} (hy : C.Near d x.strings y) {a : S.Rung → unitBall F.K}
    (ha : ∀ r, ‖a r‖ = Real.exp (-d.rung r)) :
    ∃ q : Cable S F, (ply x ((WittVector.teichmuller R.p ∘ a) * q)).strings = y := by
  obtain ⟨z,hz,h⟩ := exists_ply hc hd x hy
  choose q hq using fun r => Contact.teich_dvd (ha r) (hz r)
  exact ⟨q, by rwa [show (WittVector.teichmuller R.p ∘ a) * q = z from (funext hq).symm]⟩

include h

lemma exists_sat (hc : BoxReady e.C)
    (x : e.C.Framed) {y : e.C.Strings} (hy : e.Fits x.strings y) :
    ∃ q, (sat e x q).strings = y :=
  exists_ply_unit hc (gate_native h) x hy (norm_tick h)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC

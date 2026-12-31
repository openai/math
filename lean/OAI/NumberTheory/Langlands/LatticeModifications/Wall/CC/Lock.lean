module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Stage
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Wavy
import OAI.AlgebraicGeometry.Langlands.Berk.BoxBuild
import OAI.AlgebraicGeometry.Langlands.Berk.Maximum

/-!
# All harmonic readings agree through deep cable shifts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC

open AlgebraicGeometry.Langlands

open Shape Scene

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}

open Sampling Duo

variable {f : Fan S} {e : Season f F} {T : Trait S} {N : Precision S}

open Berk

section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [IsAlgClosed K]

abbrev Disk (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] :=
  TateAlg Unit K

-- As in OAI.AlgebraicGeometry.Langlands.Berk.Maximum (private disk_eq)
omit [CompleteSpace K] in
private theorem const_bline {f : K → ℝ} {d : BLine.Disk K}
    (hf : BLine.HarmOn d.closed f) {a : K} (ha : BLine.pt a ∈ d.closed) :
    f a = BLine.extend f d.g := by
  rw [← (hf _ ha).extend_pt]
  apply le_antisymm (hf.wpshOn.disk_le ha)
  have h := hf.neg.wpshOn.disk_le ha
  rwa [(hf _ ha).extend_neg, (hf _ d.g_mem_closed).extend_neg, neg_le_neg_iff] at h

lemma disk_inner {f : (Disk K →ₐ[K] K) → ℝ}
    (hf : HarmOn Set.univ f) {x y : Disk K →ₐ[K] K}
    (hx : ‖x (TateAlg.X ())‖ < 1) (hy : ‖y (TateAlg.X ())‖ < 1) :
    f x = f y := by
  let b := tate_model K
  obtain ⟨r,hr,r1⟩ := BLine.exists_norm_between K
    (le_max_of_le_left (norm_nonneg _)) (max_lt hx hy)
  let d : BLine.Disk K :=
    ⟨0,‖r‖,lt_of_le_of_lt (le_max_of_le_left (norm_nonneg _)) hr,r,rfl⟩
  have g : BLine.HarmOn d.closed (f ∘ b.point) := by
    intro z hz
    have hz' : z ∈ interior (unitDisk K).box.set := by
      rw [(unitDisk K).box_set]
      exact interior_maximal (unitDisk K).opened_subset_closed (unitDisk K).isOpen_opened
        (lt_of_le_of_lt hz r1)
    rw [← b.line_back (interior_subset hz')]
    exact (b.harm_iff (by rw [b.line_back (interior_subset hz')]; exact hz')).mp (hf _ trivial)
  have q (x : Disk K →ₐ[K] K) (hx : ‖x (TateAlg.X ())‖ ≤ ‖r‖) :
      f x = BLine.extend (f ∘ b.point) d.g := by
    have m : BLine.pt (x (TateAlg.X ())) ∈ d.closed := by
      change dist _ 0 ≤ _
      rwa [dist_zero_right]
    simpa using const_bline g m
  exact (q _ ((le_max_left ..).trans hr.le)).trans
    (q _ ((le_max_right ..).trans hr.le)).symm

end

variable {C : Scene S F}

def Adjacent (s : ℝ) (x : C.Framed) (v : F.Vec S.Rung)
    (y : C.Framed) (w : F.Vec S.Rung) : Prop :=
  Tune.Near (.const s) (Tune.ofFramed x) (Tune.ofFramed y) ∧
    ∀ i, ‖v i - w i‖ ≤ Real.exp (-s)

/-- Readings on a family are harmonic if the family stays very close to
a fixed center. -/
def Stable (s : ℝ) (V : C.Framed → F.Vec S.Rung → ℝ) : Prop :=
  ∀ (a : C.FlatArc (Disk F.K)) (w : F.FlatVec S.Rung (Disk F.K)) x v,
    (∀ p, Adjacent s x v (a.eval p) (w.atPt p)) →
    HarmOn Set.univ fun p => V (a.eval p) (w.atPt p)

private abbrev Q (F : FieldOver R.toGround) := F.perf (Disk F.K)
private abbrev P (F : FieldOver R.toGround) := Disk F.K →ₐ[F.K] F.K

private def Z (F : FieldOver R.toGround) : (Q F).ball :=
  ⟨Ban.of F.K _ (TateAlg.X ()),(Ban.norm_of_le _).trans (by simp)⟩

private def atZ (p : P F) := (F.eval p).ball (Z F)

private lemma atZ_eq (p : P F) : (atZ p : F.K) = p (TateAlg.X ()) := Ban.eval_of ..

private lemma exists_Z (x : unitBall F.K) : ∃ p : P F, atZ p = x :=
  ⟨TateAlg.eval _ (fun _ => x.1) (fun _ => .of_norm_le_one x.2),
    Subtype.ext ((atZ_eq _).trans (TateAlg.eval_X ..))⟩

variable {s : ℝ}

private lemma ply_const (hs : 0 < s) (x : C.Framed) (v : F.Vec S.Rung)
    (q : Cable S F) (u : F.Vec S.Rung)
    (hq : Swell F.osc (.const s) q) (hu : ∀ i, ‖u i‖ ≤ Real.exp (-s))
    {V : _} (h : Stable s (C:=C) V)
    {t : unitBall F.K} (ht : ‖t‖ < 1) :
    V x v = V (ply x (fun r => WittVector.teichmuller R.p t * q r))
      (fun i => v i + t * u i) := by
  let b i := WittVector.teichmuller R.p (Z F) * (Q F).incl.w (q i)
  let d (i : S.Rung) : (Q F).ball :=
    (Q F).incl.ball (v i) + Z F * (Q F).incl.ball (u i)
  let w : F.FlatVec S.Rung (Disk F.K) := d
  have hb : Swell (Q F) (.const s) b :=
    fun i => Ideal.mul_mem_left _ _ ((Q F).incl.w_bracket _ (hq i))
  obtain ⟨a,ha⟩ := flat_ply hs (.const x) hb
  simp only [FlatArc.eval_const] at ha
  have we (p : P F) : w.atPt p = fun i => v i + atZ p * u i := by
    funext i
    have eq z : (F.eval p).ball ((Q F).incl.ball z) = z := by
      rw [← RingHom.comp_apply, ← Osc.Hom.ball_comp, Osc.Hom.comp_incl]; rfl
    change (F.eval p).ball (d i) = _
    dsimp only [d]
    rw [map_add,map_mul,eq,eq]; rfl
  have adj p : Adjacent s x v (a.eval p) (w.atPt p) := by
    rw [ha,we]
    refine ⟨slide_near _ (.const hs) (hb.map _),fun i => ?_⟩
    rw [sub_add_cancel_left,norm_neg,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (atZ p).2).trans (hu i)

  have be (p : P F) : (F.eval p).w ∘ b = fun i =>
      WittVector.teichmuller R.p (atZ p) * q i := by
    funext i
    dsimp only [Function.comp_apply,b]
    rw [map_mul,w_teich,w_pull]
    rfl
  obtain ⟨p0,h0⟩ := exists_Z (F:=F) 0
  obtain ⟨p1,h1⟩ := exists_Z t
  have e0 : a.eval p0 = x := by
    rw [ha, be,h0]
    have z : (fun i => WittVector.teichmuller R.p 0 * q i) =
        WittVector.teichmuller R.p ∘ (0 : F.Vec S.Rung) := by funext; simp
    rw [z]
    exact x.button_zero
  have v0 : w.atPt p0 = v := by rw [we,h0]; simp
  have y := disk_inner (h a w x v adj) (x:=p0) (y:=p1)
    (by rw [← atZ_eq,h0]; simp) (by rw [← atZ_eq,h1]; exact ht)
  rw [e0,v0,ha,we,be,h1] at y
  exact y

private lemma ply_deep (hs : 0 < s)
    {k : ℝ} {t : unitBall F.K} (ht : ‖t‖ < 1) (hk : ‖t‖ = Real.exp (-k))
    (x : C.Framed) {v w : F.Vec S.Rung} {q : Cable S F}
    (hq : Swell F.osc (.const (k+s)) q)
    (hw : ∀ i, ‖v i - w i‖ ≤ Real.exp (-(k+s)))
    {V} (h : Stable s (C:=C) V) :
    V x v = V (ply x q) w := by
  have he : Real.exp (-(k+s)) = ‖t‖ * Real.exp (-s) := by
    rw [hk,← Real.exp_add]; congr 1; ring
  choose z hz using fun i => Contact.teich_dvd hk
    ((hq.mono (Depths.const_mono (le_add_of_nonneg_right hs.le))) i)
  have sz : Swell F.osc (.const s) z :=
    fun i => (Contact.teich_mul_depth hk).mp ((hz i) ▸ hq i)
  have dv i : ‖w i - v i‖ ≤ ‖t‖ * Real.exp (-s) := by
    rw [norm_sub_rev, ← he]; exact hw i
  choose u hu using fun i => ball_dvd ((dv i).trans
    (mul_le_of_le_one_right (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.le))))
  have su i : ‖u i‖ ≤ Real.exp (-s) := by
    have := dv i
    rw [hu, norm_mul, mul_le_mul_iff_right₀ (hk.symm ▸ Real.exp_pos _)] at this
    exact this
  rw [ply_const hs x v z u sz su h ht, ← funext hz]
  exact congrArg _ (funext fun i => by rw [← hu,add_sub_cancel])

open Filter

/-- Plateau mechanism: all stable readings agree, through common depth,
for suitable realizations of nearby pairs. -/
lemma lock (h : e.Active T N) (hc : BoxReady e.C) (hs : 0 < s) :
    ∃ t, ∀ x ∈ e.here, ∀ y ∈ e.C.duo.ball x t,
      y ∈ e.here ∧ e.shortfall y = e.shortfall x ∧
      ∃ a a' : Cradle e, a.site = x ∧ a'.site = y ∧
        ∀ V, Stable s V → V a.x a.vec = V a'.x a'.vec := by
  obtain ⟨r,g,f,k⟩ := ((large_enough (gate e)).and
    ((large_enough (f.depths e.finish)).and (eventually_ge_atTop (e.L+s)))).exists
  have rr : r ≤ 2*r := by linarith [h.L_pos]
  refine ⟨2*r,fun x hx y hy => ?_⟩
  obtain ⟨a,rfl⟩ := exists_cradle h hc hx
  obtain ⟨j,p,rfl⟩ := exists_twist h hc (by linarith [h.L_pos])
    (g.trans (Depths.const_mono rr)) a hy
  refine ⟨Cradle.here _ h,shortfall_eq (f.trans (Depths.const_mono rr)) hy,
    a,j.go a,rfl,rfl, fun V hv => ?_⟩
  have g' : gate e ≤ .const (2 * r / 2) := by rw [mul_div_cancel_left₀ _ (by norm_num)]; exact g
  exact ply_deep hs h.small h.exp a.x
    (p.near_front.mono (Depths.const_mono (k.trans rr)))
    (fun i => (p.vec a h g' i).trans (Real.exp_le_exp.mpr (by linarith))) hv

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC

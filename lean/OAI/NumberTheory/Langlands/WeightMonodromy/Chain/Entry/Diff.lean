module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Job.Tubes

/-!
# Difference readings for field transfer

Paper 7 K1. Embed the original field F into a field of the bench.
Purchase window readings on the differences of the inputs in each sector,
on a log-band of width log(card F). These transfer the original
full-band chain readings to the requested windows of the bench.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Chain

open MeasureTheory Analysis.Langlands.Square MT Set
open Filter EN

variable {B : Bank} {p : ℕ} [Fact p.Prime] {O : Optic B p .zoom} {J : Job}
  {w : Bench O J} {F : Type} [Field F] [Finite F]

/-- Setup for the transfer. -/
structure Entry (w : Bench O J) (F : Type) [Field F] where
  i : ℕ
  k : ℕ
  apart : i ≠ k
  fresh : Disjoint w.keys {i,k}
  K : Sample p 0
  width : K.width = J.W
  iso : F ≃+* K
  sub : K ≤ w.A

namespace Entry

variable (e : Entry w F)

def keys : Set ℕ := {e.i, e.k}
def x := leaf e.i J.anchor F
def y := leaf e.k J.drive F
def link := J.t.chain J.m e.x e.y
def z := e.link J.m

lemma uses_x : Uses e.keys e.x := uses_leaf (by simp [keys])
lemma uses_y : Uses e.keys e.y := uses_leaf (by simp [keys])
lemma uses_link (j) : Uses e.keys (e.link j) :=
  J.t.uses_chain J.m e.uses_x e.uses_y j
lemma uses_z : Uses e.keys e.z := e.uses_link J.m

def push (v : Ω → F) : Ω → w.A := fun o => Sample.incl e.sub (e.iso (v o))

def original (M : Model B) : Prop :=
  M.Tap (fun _ => J.prior) e.x ∧ M.Tap (fun _ => J.H) e.z

def deltaA := e.push e.x - w.x
def deltaB := e.push e.y - w.y

def inputs (M : Model B) : Prop :=
  w.read M e.deltaA (J.boxA J.ceiling) ∧ w.read M e.deltaB (J.boxB J.ceiling)

/-- Propagate the difference across an angular fragment of F. -/
lemma residual [B.OK] [FiniteAPI B.geo] (M : Model B) {j : ℕ} (hj : j < J.m) :
    M.Clear (J.strip (j+1)) (e.push (e.link j) * e.push e.y - e.push (e.link (j+1))) := by
  have hu : Uses e.keys (e.link j * e.y) :=
    (e.uses_link j).map₂ e.uses_y (· * ·)
  have hs := (J.strip_sec hj).meas
  have eqn : frag (J.strip (j+1)) (e.link j * e.y) = e.link (j+1) := by
    rw [link,Template.chain]; rfl
  have hm := (M.clear_frag hu hs).2
  rw [eqn] at hm
  intro h hh
  let φ : F →+* w.A := (Sample.incl e.sub).comp e.iso.toRingHom
  rw [show e.push (e.link j) * e.push e.y - e.push (e.link (j+1)) =
    fun o => φ ((e.link j * e.y) o - e.link (j+1) o) from by
      ext; rw [map_sub,Pi.mul_apply,map_mul]; rfl]
  exact (hm h hh).comp (C := w.field) φ.toAddMonoidHom (B.shade_additive _ _ (reg_patch hs _) _)

variable [O.OK] [FiniteAPI B.geo]

private lemma pays_small {M : Model B} {s} {v : Ω → w.A} {S} (hv : Uses S v) :
    w.Pays M v s 0 :=
  .of_read (scoped_zero (s := s)) (w.read_zero M hv)
    (fun z _ => by simp)

variable [B.OK] [TapAPI B]

lemma pays_link {M} (h : e.inputs M) {j} (hj : j ≤ J.m) :
    w.Pays M (e.push (e.link j) - w.link j) (J.strip j)
      (J.line (J.share j) j) := by
  induction j with
  | zero =>
    rw [w.link_zero,link,Template.chain]
    exact .of_read (J.boxA_scoped J.ceiling_pos.le) h.1 (J.line_init le_rfl)
  | succ j ih =>
    have jl : j ≤ J.m := by omega
    have prev := ih jl
    have driv : w.Pays M (e.push e.y - w.y) J.drive (J.line J.β 0) :=
      .of_read (J.boxB_scoped J.ceiling_pos.le) h.2 (J.line_init J.αβ)
    have a : M.TypeOn (J.strip j) (e.push (e.link j)) :=
      (J.type_chain M (M.typeOn_leaf e.i J.anchor_sec.region F)
        e.uses_x e.uses_y jl).map (fun x => Sample.incl e.sub (e.iso x))
    have b : M.TypeOn J.drive (e.push e.y) :=
      (M.typeOn_leaf e.k J.drive_sec.region F).map (fun x => Sample.incl e.sub (e.iso x))
    -- Difference of products.
    have p₁ := prev.mul (pays_small w.uses_y) (J.strip_sec jl) J.drive_sec
      (type_sub a (w.type_link M jl) (J.strip_sec jl).region) (w.type_y M)

      (J.sound_line (J.α_share _) (J.share_le jl)) soundFee_zero (J.step_link hj)
    have hu : Uses e.keys (e.push (e.link j)) :=
      (e.uses_link j).map (fun x => Sample.incl e.sub (e.iso x))
    have p₂ := (pays_small hu).mul driv (J.strip_sec jl) J.drive_sec
      a (type_sub b (w.type_y M) J.drive_sec.region)
      soundFee_zero (J.sound_line J.αβ J.βle) (J.step_drive hj)
    have hs := (J.strip_sec hj).meas
    have hm := (M.clear_frag (w.uses_tail j) hs).2
    rw [← w.link_succ] at hm
    change M.Clear _ (w.link j * w.y - w.link (j+1)) at hm
    have res := ((p₁.add p₂).add (.clear hm hs)).sub (.clear (e.residual M hj) hs)
    convert res using 1
    ring

omit [Finite F] [B.OK] [TapAPI B] in
private lemma read_push {M : Model B} {s I c} {v : Ω → F} (hc : 0 ≤ c)
    (hf : Scoped J s (rect s I c)) (hv : M.Tap (fun _ => c) v) :
    w.read M (e.push v) (rect s I c) :=
  (hv.read w.field (fun x => Sample.incl e.sub (e.iso x))).mono
    (plain_le_shade O (w.fit hf) (reg_const _) (fun _ => hc)
      (indicator_le_self' (f := fun _ => c) (fun _ _ => hc)))

lemma start {M} (h : e.inputs M) (h₀ : e.original M) :
    w.start M := by
  refine ⟨⟨?_, w.read_zero M w.uses_y⟩,?_⟩
  · have hd : w.read M (e.push e.x - w.x) J.initial :=
      Model.Read.mono h.1
        (w.probe_mono J.initial_scoped (J.boxA_scoped J.ceiling_pos.le)
          (by intro z; unfold Job.initial Job.boxA rect;
              by_cases h : z ∈ J.anchor ×ˢ J.band J.α
              · rw [indicator_of_mem h,indicator_of_mem h]; exact J.prior_le
              · rw [indicator_of_notMem h,indicator_of_notMem h]) )
    rw [← sub_sub_cancel (e.push e.x) w.x]
    exact Model.Read.sub (e.read_push J.prior_nonneg J.initial_scoped h₀.1) hd
  · have hd : w.read M (e.push e.z - w.z) J.demand :=
      e.pays_link h le_rfl (by rw [J.strip_last]; exact J.demand_scoped) J.line_demand
    rw [← sub_sub_cancel (e.push e.z) w.z]
    exact Model.Read.sub (e.read_push J.Hpos.le J.demand_scoped h₀.2) hd

variable [EmCore B.geo]

omit [Finite F] in
private lemma return_one {M : Model B} {s c k} {v : Ω → F} {u : Ω → w.A} {S}
    (hs : MeasurableSet s) (hc : 0 ≤ c)
    (hf : Scoped J s (rect s (J.band k) c))
    (h : w.read M (e.push v - u) (rect s (J.band k) c))
    (hu : M.Hot u) (hv : M.TypeOn s v) (hv' : Uses S v) :
    M.Tap (fun _ => c) v := by
  have hp : w.read M (e.push v) (rect s (J.band k) c) := by
    have hr := ((hu c).read w.field id).mono
      (plain_le_shade O (w.fit hf) (reg_const _) (fun _ => hc)
        (indicator_le_self' (f := fun _ => c) (fun _ _ => hc)))
    rw [← sub_add_cancel (e.push v) u]
    exact Model.Read.add h hr
  let K := labOf e.K
  let vb : Ω → K := fun a => e.iso (v a)
  have h0 : M.Read (Em.c B.geo K 0) vb :=
    ⟨(hv'.map e.iso).cyl,M.low K _ ((hv'.map e.iso).mono (subset_univ _))⟩
  have hn : Narrow e.K.width (J.band k) := by
    rw [e.width]
    unfold Job.band
    exact ⟨_,Ioo_subset_Icc_self.trans (Icc_subset_Icc_right (by linarith))⟩
  have hr : M.Read (B.screen K s c) vb := by
    change M.Read (B.screen (labOf e.K) s c) vb
    rw [← plain_rect O hs measurableSet_Ioo hn ((J.band_length _).trans e.width.symm) hc]
    refine h0.yields₂ hp h0.cyl (fun z h0 hp => ?_)
    exact (O.laws.plain_reduce le_rfl e.K w.A (Sample.incl e.sub) (by simp)
      (fit_mask (mask_rect hs measurableSet_Ioo hn hc) hn) (w.fit hf)
      _ _).mpr ⟨h0,hp⟩
  have hr' : M.Read (B.shade K (fun _ => c)) vb := by
    rw [show (fun _ => c) = patch s c ⊔ patch sᶜ c from by
      ext z; by_cases hz : z ∈ s <;> simp [patch,hz,hc]]
    exact TapAPI.read_sup (reg_patch hs _) (reg_patch hs.compl _) hr
      ((hv c hc).read K e.iso)
  have hr'' := (hr'.tap (IsTap.const c)).map (show K → F from e.iso.symm)
  convert hr'' using 1
  ext z; exact (e.iso.symm_apply_apply _).symm

def recovered (M : Model B) : Prop :=
  M.Tap (fun _ => J.ceiling) e.x ∧ M.Tap (fun _ => J.ceiling) e.y

lemma recover {M} (h : e.inputs M) (hot : M.HotOn w.keys) :
    e.recovered M :=
  ⟨e.return_one J.anchor_sec.meas J.ceiling_pos.le (J.boxA_scoped J.ceiling_pos.le)
    h.1 (hot w.uses_x) (M.typeOn_leaf _ J.anchor_sec.region F) e.uses_x,
   e.return_one J.drive_sec.meas J.ceiling_pos.le (J.boxB_scoped J.ceiling_pos.le)
    h.2 (hot w.uses_y) (M.typeOn_leaf _ J.drive_sec.region F) e.uses_y⟩

end Entry
end OAI.NumberTheory.Langlands.WeightMonodromy.Chain

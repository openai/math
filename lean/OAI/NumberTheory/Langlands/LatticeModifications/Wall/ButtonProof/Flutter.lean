module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Button
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ButtonProof.GleamStep
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ButtonProof.SpotSweep

/-! # Propagate scaled tangents through the path -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.ButtonProof
open Tags _root_.OAI.NumberTheory.Langlands.Witt

variable {R : Roster} {F : FieldOver R.toGround}
variable {S : Shape R} {C : Scene S F}
local notation "D" => F.osc.Frame
local notation "A" => F.osc.W
local notation "O" => F.osc.ball
local notation "kL" => Laurent R.p (resField F.K)
local notation "ι" => algebraMap A D
local notation "J" => F.osc.depth
local notation "ρ" => Frame.red R.p F.K
open Shape Gauge
variable {I : Type}
local notation "Ω" => (I → O)
open Scene Tune

variable {b : Prism F} {c : C.Framed}

structure Flutter (b : Prism F) (c : C.Framed) (I : Type) where
  x : (I → O) → C.Framed
  u : (I → O) → S.Rung → A
  data (z) : (ofFramed (x z)).data =
    (ofFramed c).data * shear (WittVector.teichmuller R.p b.α • u z)
  near (z) : Tune.Near (.const b.a) (ofFramed c) (ofFramed (x z))
  glint (r) : (fun z => ι (u z r)) ∈ shimmer F I

variable (X Y : Flutter b c I) (i : R.I)

local notation "P" => S.profile i
local notation "T" => C.tags i

lemma Flutter.data_i (z) :
    (X.x z i).data = (c i).data.shift (fun r => WittVector.teichmuller R.p b.α *
      X.u z (toRung ⟨i,r⟩)) := by
  have h := congrFun (X.data z) i
  rw [mul_shear] at h
  exact h

lemma Flutter.close_eq (z) :
    (X.x z i).close = (X.x z i).latFrame (Fin.last _) * Gauge.map ι (c i).data.last := by
  rw [(X.x z i).close_eq, X.data_i]
  rfl

lemma Flutter.post_eq (z) (j : (P).Panel) :
    (X.x z i).post j = (X.x z i).prev j *
      (Gauge.map ι ((c i).data.before j) *
        ((P).step j).upper (b.depth • (fun q => ι (X.u z (toRung ⟨i,j,q⟩))))) *
      ((P).step j).diag ((T).z j) := by
  rw [(X.x z i).post_eq,X.data_i,Profile.VertexData.before_shift,map_mul,Step.map_upper]
  simp only [map_mul]
  rfl

def flash (z : Ω) (r : S.Rung) : kL :=
  ρ (ι (Y.u z r)) - ρ (ι (X.u z r))

def phase {n : ℕ} {E : Type} {p : Profile n E} : p.Panel → ℕ
  | .inl j => j
  | .inr _ => 0

def Sync (n : ℕ) (z z' : Ω) : Prop :=
  ∀ j : (P).Panel, phase j < n → ∀ q,
    flash X Y z (toRung ⟨i,j,q⟩) = flash X Y z' (toRung ⟨i,j,q⟩)

def PostLead (j : (P).Panel) (v : Ω → MatFamily ((P).size j) ((P).Factors j) kL) : Prop :=
  ∀ z z', Sync X Y i (phase j) z z' →
    v z - v z' = ((P).step j).off (fun q =>
      let r := toRung ⟨i,j,q⟩
      Laurent.pz R.p _ (-1) * (flash X Y z r - flash X Y z' r))

lemma PostLead.eq {j v} (h : PostLead X Y i j v) {z z'}
    (k : Sync X Y i (phase j + 1) z z') : v z = v z' := by
  rw [← sub_eq_zero, h _ _ (fun j hj => k j (Nat.lt_succ_of_lt hj))]
  simp only [k j (Nat.lt_succ_self _), sub_self,mul_zero]
  exact Step.off_zero _

def FromZero (s : ℝ) : Prop :=
  Gleam b s (fun z => ((X.x z i).latFrame 0)⁻¹ * (Y.x z i).latFrame 0) 0

def LatGlow (s : ℝ) (j : (P).Vertex) : Prop :=
  ∃ v, Gleam b s (fun z => ((X.x z i).latFrame j)⁻¹ * (Y.x z i).latFrame j) v ∧
    ∀ z z', Sync X Y i j z z' → v z = v z'

def PostGlow (s : ℝ) (j : (P).Panel) : Prop :=
  ∃ v, Gleam b s (fun z => ((X.x z i).post j)⁻¹ * (Y.x z i).post j) v ∧
    PostLead X Y i j v

lemma glow_step {s} (j : (P).Panel) {v}
    (g : Gleam b s (fun z => ((X.x z i).prev j)⁻¹ * (Y.x z i).prev j) v)
    (k : ∀ z z', Sync X Y i (phase j) z z' → v z = v z') :
    PostGlow X Y i s j := by
  refine ⟨_, gleam_step ((P).step j) _ _ ?_ _ _ ?_ ?_ _ _ _ _
      (X.post_eq i · j) (Y.post_eq i · j) g, fun z z' hz => ?_⟩
  · rw [(T).z_val]
    exact tag_res (C.tag ⟨i,j⟩)
  · exact fun _ => X.glint _
  · exact fun _ => Y.glint _
  · unfold turn
    rw [k z z' hz, add_sub_add_left_eq_sub, sub_eq_iff_eq_add, ← Step.off_add]
    congr 1
    funext q
    simp [flash,mul_sub]

lemma glow_lat {s} (zero : FromZero X Y i s) (j) : LatGlow X Y i s j := by
  induction j using Fin.induction with
  | zero => exact ⟨_,zero,fun _ _ _ => rfl⟩
  | succ j ih =>
    obtain ⟨v,g,k⟩ := ih
    obtain ⟨w,m,n⟩ := glow_step X Y i (.inl j) g k
    exact ⟨_,m,fun _ _ h => n.eq _ _ _ h⟩

lemma glow_zero {s} (le : b.a ≤ s) : FromZero X Y i s := by
  have ok : (T).DepthOK J R.p := C.depthOK F.osc i
  refine expand (FromZero X Y i) ok.one_lt b.pos le ?_ ?_
  · refine Gleam.init _ (fun z => ?_)
    have box : Tags.Framed.Box J (fun _ => b.a) (X.x z i) (Y.x z i) :=
      ((X.near z).symm.trans (Y.near z)).box i
    have g := box.latFrame ok (.const ok.one_lt.le b.pos) 0
    simpa using (Congr.refl _ ((X.x z i).latFrame 0)⁻¹).mul g.symm
  intro t d _ _ _ le' zero
  obtain ⟨v,g,_⟩ := glow_lat _ _ _ zero (Fin.last _)
  have k := (g.conj (Gauge.map ι (c i).data.last)).frob R.σ
  unfold FromZero
  simp_rw [Tags.Framed.latFrame_zero, X.close_eq,Y.close_eq,← map_inv, ← map_mul]
  simpa only [mul_inv_rev,mul_assoc] using! k.mono le'

lemma glow {s} (le : b.a ≤ s) (j) : PostGlow X Y i s j := by
  cases j with
  | inl j =>
    obtain ⟨_,g,k⟩ := glow_lat _ _ _ (glow_zero X Y i le) j.castSucc
    exact glow_step _ _ _ _ g k
  | inr j =>
    exact glow_step _ _ _ _ (Gleam.init _ (by simp [Tags.Framed.prev]))
      (fun _ _ _ => rfl)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.ButtonProof

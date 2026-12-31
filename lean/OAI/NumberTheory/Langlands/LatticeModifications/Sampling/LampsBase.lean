module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Lamps
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Kindle

/-! # Clearance for a registry -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open AG Space Wall _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} [NeZero O.level] {σ : Type}
    {Y : Deck O σ} {D : Setting R} {r : Reading D O}
    {F : FieldOver R.toGround} {C : Scene S F}
    {s₀ : Y.special.gd.Pixel} {Z : Set (Y.space F.ring)} {P : Y.Spar}
    {d : ℕ} {H : Hasse s₀ d} {B : Set (Face H)} {N : Cone d}
    {ct : Y.Activation r C}
    {X : Type} [MulAction R.JAll X] {W : World C σ X}
    {ℓ : D.Stone} {m : ℝ} {u : X → ℝ}
open Shape MulOpposite Filter _root_.Topology
open scoped Ultra

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
         [Good (pt R.k)] [ChartChow R.k]

variable {K : Registry H r}

private abbrev span (d) := band (ι := Fin d) ⟨(↑),Fin.val_injective⟩

private lemma eventually_span (N : Cone d) (q : ℝ) {m ξ : ℝ}
    (hp : 0 < m) (px : 0 < ξ) :
    ∀ᶠ s in 𝓝[>] 0, ∀ w ∈ span d s, N.Level d w ∧ (∀ i, w i < m) ∧
      ∃ t : ℝ, 0 ≤ t ∧ (∀ i, w i ≤ t) ∧ q*t ≤ ξ / 2 := by
  have h : Tendsto (fun s => 2*s) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0:ℝ))
      (show Tendsto id (𝓝 0) (𝓝 0) from tendsto_id)).const_mul 2
  filter_upwards [self_mem_nhdsWithin,h.eventually (gt_mem_nhds hp),
    h.eventually (gt_mem_nhds N.bound_pos),
    (h.const_mul q).eventually (ge_mem_nhds (show q*0 < ξ/2 by rw [mul_zero]; positivity)),
    (h.const_mul N.ratio).eventually (gt_mem_nhds (show N.ratio*0 < 1 by simp)),
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one)] with s pos hi bd q r one w hw
  change 0 < s at pos
  have a (i : Fin d) : w i ∈ Set.Ioo (s^(i.val+1)) (2*s^(i.val+1)) := hw i trivial
  have up i : w i ≤ 2*s := (a i).2.le.trans (by
    gcongr; simpa using pow_le_pow_of_le_one pos.le one (show 1 ≤ i.val+1 by omega))
  refine ⟨⟨le_rfl,fun {i} _ => (pow_pos pos _).trans (a i).1,
    fun h => by omega,fun i => (up i).trans_lt bd,?_⟩,
    fun i => (up i).trans_lt hi,_,by positivity,up,q⟩
  intro i j lt _
  have : 0 ≤ N.ratio := zero_le_one.trans N.one_le
  refine lt_trans ?_ (a i).1
  calc
    _ ≤ N.ratio * (2*s^((i.val+1)+1)) :=
      mul_le_mul_of_nonneg_left ((a j).2.le.trans (by
        gcongr 2*?_; exact pow_le_pow_of_le_one pos.le one (by omega))) this
    _ = N.ratio * (2*s) * s^(i.val+1) := by rw [pow_succ]; ring
    _ < _ := mul_lt_of_lt_one_left (pow_pos pos _) r

omit [NeZero O.level] [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [Good (pt R.k)] [ChartChow R.k] in
private theorem desks [ChartedAPI R.k] (P : Y.Spar)
    (a : Atrium H) (ax : Axled B) (fin : B.Finite) (h : Y.Clings Z s₀) :
    ∀ᶠ n in atTop, Desk P Z B (Cone.tight d n) := by
  have := fin.to_subtype
  have cl := (s₀.closed_inc a.sp).comp a.closed
  have t := eventually_all.mpr fun p : B => eventually_all.mpr fun q : B =>
    Face.eventually_fence p q P.toSpan a.cuts cl.defines a.charted P.charted _
      (clear_tint cl.defines h q.val.x)
  exact t.mono fun n k =>
    ⟨fin,ax.covered a.cuts,cl,h,fun p hp q hq => k ⟨p,hp⟩ ⟨q,hq⟩⟩

variable {ξ : ℝ} {L : Lamps K P Z ξ} {t : unitBall F.K}

structure Lamps.Base (L : Lamps K P Z ξ) (t : unitBall F.K) (δ : ℝ) : Prop where
  eq (i) : (L.c i).t = t
  pos : 0 < δ
  still : StillCenter s₀
  arrives (d p w) : ∃! x, Y.Arrived r t d p w x
  shallow : ∀ w ∈ L.Ω, ∀ i, ‖t‖ < Real.exp (-w i)
  stable (i) : (L.c i).Stable r t δ
  desk (i) : Desk P ((L.c i).aura (F:=F)) L.bank L.cone

theorem Lamps.prepare [RetentionAPI] [Finite σ] [UltraCharted R.k]
    [ChartDimAPI R.k] [SprayAPI R.toGround] [WingIsolation R]
    [RoomLaw R] [MeadowQP R.toGround] [Clearance R.toGround]
    (K : Registry H r) (P : Y.Spar) (a : Atrium H) (h : Y.Clings Z s₀)
    (still : StillCenter s₀) (ht : 0 < -Real.log ‖t‖)
    (arr : ∀ d p w, ∃! x, Y.Arrived r t d p w x) (px : 0 < ξ) :
    ∃ (L : Lamps K P Z ξ), ∃ δ, L.Base t δ := by
  choose k lit e using fun i =>
    Wick.exists_lit (K.lamp i) P a.charted ((s₀.closed_inc a.sp).comp a.closed) h ht
  obtain ⟨B,s,f,p⟩ := pulsed_exists a.toFirm a.cuts
    (Set.finite_range fun i => (K.lamp i).face)
  obtain ⟨B',s',f',ax⟩ := axled_exists a.toFirm a.cuts f
  obtain ⟨n,dsk,dsk'⟩ := ((desks P a ax f' h).and
    (eventually_all.mpr fun i => desks P a ax f' (lit i).clings)).exists
  obtain ⟨scale,band,pos,E⟩ := ((eventually_span (Cone.tight d n) H.q ht px).and
    (eventually_mem_nhdsWithin.and (eventually_all.mpr e))).exists
  choose c eq ct cs shines using E
  have nz : t ≠ 0 := by rintro rfl; simp at ht
  obtain ⟨δ,st,pδ⟩ := ((eventually_all.mpr fun i =>
    (k i).stable (r:=r) (MeadowQP.pqp _) a.toValid nz (lit i).spark).and
    (eventually_gt_atTop 0)).exists
  have pu : Pulsed B' := by
    intro j h z hz
    obtain ⟨a,ha,e⟩ := p j h z hz
    exact ⟨a,s' ha,e⟩
  refine ⟨⟨_,_,dsk,ax,pu,c,fun i => eq i ▸ lit i,shines,
    fun i => s' (s ⟨i,rfl⟩),span d scale,band_open ..,band_nonempty _ pos,
    fun i => by rw [(shines i).band,cs i],
    fun w h => (band w h).1,fun w h => (band w h).2.2⟩,δ,
    ct,pδ,still,arr,?_,?_,?_⟩
  · intro w h i
    exact (Real.log_lt_iff_lt_exp (norm_pos_iff.mpr nz)).mp
      (by linarith [(band w h).2.1 i])
  · intro i
    change (c i).Stable ..
    rw [eq]; exact st i
  · intro i
    change Desk P ((c i).aura (F:=F)) _ _
    rw [eq]; exact dsk' i

namespace Lamps.Base
variable {δ b : ℝ} (ba : L.Base t δ)

/-- Use an arbitrary polar display at an anchor. -/
@[expose] def cast (v : W.Valid) (cp : W.Compatible ct P)
    (deep : δ ≤ b / 2) (close : ‖ct.t - t‖ ≤ Real.exp (-δ))
    (i : K.ribbon.I) (f : C.Framed) (a : (L.c i).Anchored f)
    (τ : F.Vec σ) (nz : ∀ i, τ i ≠ 0)
    (p : World.Display C σ X) {s} (h : s < b) (pol : W.Polar τ s f p) :
    Cast (L.c i) W ct b where
  shines := L.shines i
  valid := v
  still := ba.still
  shallow := by rw [L.shell,ba.eq]; exact ba.shallow
  dim := (L.lit i).shines
  crosses := Wick.crosses (L.lit i) cp v (ba.desk i)
    Set.Subset.rfl (L.inBank i) (by rw [L.shell]; exact L.level)
  arrives := by rw [ba.eq]; exact ba.arrives
  δ := δ
  pos := ba.pos
  deep := deep
  close := by rw [ba.eq]; exact close
  stable := by rw [ba.eq]; exact ba.stable i
  f := f
  anchored := a
  τ := τ
  nz := nz
  threshold := s
  lt := h
  p := p
  polar := pol

end Lamps.Base
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling

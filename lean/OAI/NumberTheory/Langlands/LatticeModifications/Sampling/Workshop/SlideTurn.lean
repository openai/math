module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.LiftGate
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.World.Tape
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Pitch
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.SlideCount

/-! # Sweeping a turn -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open AG Space Wall _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
    {Y : Deck O σ} {D : Setting R} {r : Reading D O}
    {F : FieldOver R.toGround} {C : Scene S F}
    {s₀ : Y.special.gd.Pixel} {Z : Set (Y.space F.ring)} {P : Y.Spar}
    {d : ℕ} {H : Hasse s₀ d} {B : Set (Face H)} {N : Cone d}
    {ct : Y.Activation r C}
    {X : Type} [MulAction R.JAll X] {W : World C σ X}
    {ℓ : D.Stone} {m : ℝ} {u : X → ℝ}
    {I : Type} {U : UFrame I} (T : TwoStage F U)

open UFrame Filter
open scoped Ultra
open MulOpposite _root_.Topology

variable {i : Fin d}

open AlgebraicGeometry.Langlands.CFF

lemma Workshop.sweep [Frames R.k F.K] [MotionAPI] [ReadingAPI] [JetLiftAPI]
    (w : Workshop W ct P Z B N ℓ m u)
    (v : Atrium H)
    {Z' : Set (Y.space F.ring)} {cr : Y.Crest ct} (correct : cr.Correct P)
    (tape : W.Tape cr s₀ Z' (price H.line) ℓ m u)
    (rings : Rings r H.line)
    {t} (ht : N.Level i.val t)
    {c : Alto B i} {k : ℝ} (g : Gleaming ct W ℓ u t c k) :
    ∃ a : ℝ, ∃ᶠ s in 𝓝[>] (0 : ℝ),
      profile B ct W ℓ u m (Cone.step i.val t 1 s) ≤
        k + (a * (k - profile B ct W ℓ u m t) + H.q) * s := by
  obtain ⟨w₀,off⟩ := Infinite.exists_notMem_finset c.L
  obtain ⟨L,lc,-,sw⟩ := tape.sweep c.over c.moving c.chart w₀ off
  obtain ⟨V,total,sound,vl⟩ := ((c.total v).and ((g.sounds v).and
    (eventually_ge_atTop L))).exists
  obtain ⟨e,⟨a,ap,sw⟩,⟨b,bp,sound⟩,ep⟩ :=
    ((sw V vl (c.ne.mono (lc.trans vl))).and (sound.and self_mem_nhdsWithin)).exists
  obtain ⟨h,hp,lift⟩ := w.liftGate v correct ht (c := c) (V := V) (e := e) ep
  obtain ⟨D,z,dp,r⟩ := VG.between F.K (lt_min ap (lt_min bp hp))
  obtain ⟨da,db,dh⟩ := show D < a ∧ D < b ∧ D < h from by simpa only [lt_min_iff] using r
  have st : Strict F.K V (fun _ => D) := fun _ _ => ⟨dp,z⟩
  have pos : 0 < price H.line c.b := by
    obtain ⟨_,_,_,_,_,_,ev,_⟩ :=
      sound _ st (fun _ _ => db.le) _ one_pos _ (lt_add_one k)
    exact rings _ c.over ⟨_,ev⟩ c.moving
  rw [total] at pos
  let p s := profile B ct W ℓ u m (Cone.step i.val t 1 s)
  have p₀ : profile B ct W ℓ u m t = p 0 :=
    congrArg _ (funext (by simp [Cone.step]))
  rw [p₀]
  refine slide_count (p := p) (S := V) (K := F.K)
    c.mass_nonneg (pos_of_mul_pos_right pos v.cuts.pos.le) dp ?_
  intro l hl
  rw [←total]
  by_contra! gap
  obtain ⟨q,qsum,ε,εp,k',kp,pit⟩ := pitch
    (K := F.K) (fun w hw => ⟨(hl w hw).1,(hl w hw).2.2⟩) gap
  obtain ⟨A,full,bow,z,j,x,ev,thr,low,near⟩ := sound _ st (fun _ _ => db.le) _ εp _ kp
  have bound : LegsBound A.Γ V D := by
    intro w h z
    exact (show z ∈ A.Γ.star _ from full.star.symm ▸ Set.mem_univ _) w h
  obtain ⟨g,join,rfl,ps⟩ := sw A full.curve (fun w h z => (bound w h z).trans da.le) j ev thr
  refine low.not_ge (pit A.Γ (fun y => u (j • g y)) ?_ ?_ z near)
  · exact fun y hy => ps _ st full _ qsum _ fun w hw =>
      (hy w hw).trans_lt (hl w hw).2.1
  intro w hw y leg
  rw [← leg]
  exact lift A (fun w h z => (bound w h z).trans dh.le) bow j ev g join w hw y
    (leg.symm ▸ (hl w hw).1)

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling

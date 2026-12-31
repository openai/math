module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Spill
public import OAI.NumberTheory.Langlands.LatticeModifications.ScaleCurtain

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.Filter _root_.Topology Lab Euler
open scoped CoeffNorm
open Film Wall Wall.Ordnance

lemma Wall.Ordnance.Offer.Screen.estimate_credit
    {R : Roster} {S : Wall.Shape R} {A : Ordnance S}
    {σ : Type} [Finite σ] {b : A.ChartBook σ}
    {F : Matinee b} {w : A.Offer σ}
    (p : w.Screen F) (C : Canvas A.D)
    (e : AfterFine A.D w.CanTest) (g : b.Scaffold)
    {t r K} {y} (hy : (orthant σ).NN y)
    (rate : Credit y t r K (w.fare b))
    {z x l m a} (box : Box (orthant σ) y r z x l m a)
    (u) :
    ‖runeAt x l (p.image C u)‖ ≤ K * (rateCap t l.length F.dim r m a * F.mass z) * ‖u‖ := by
  refine C.by_menu e _ (isClosed_le (p.continuous_rune ..).norm
    (continuous_const.mul continuous_norm)) ?_ u
  intro P k c
  have := g.ample
  obtain ⟨X,h,s,r⟩ := (g.active.and ((k.serves p.valid g).and (rate.menu p.valid g e k c))).exists
  obtain ⟨s⟩ := s h
  change ‖runeAt x l (p.image C (C.inc (A.D.plaques.launch (P.step c))))‖ ≤
    _ * ‖P.step c‖
  erw [p.shows C k s c,plate,map_sum]
  simp_rw [map_smul]
  exact r s (p.ok.meter h x l) _ (fun _ hc => p.ok.value h hy hc box)


namespace Wall.WT

open AG Space _root_.Filter Ordnance Lamp Mint

variable {R : Roster} {S : Shape R}
    [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
    [ReelBase R] [ReelLegend R]
    {σ τ : Type} [Finite σ] [Finite τ]

variable {A B : Ordnance S} {d : Dial S σ} {g : Dial S τ}
    {f : Chord (A.usingLabels B.D) σ B τ}
    {i : R.I} {j : ℕ} {e : (S.profile i).Aux → ℕ}
    [R.Valid] [MarkProper R.p R.k R.n R.E] [AG.Good (pt R.k)]
    [ChowPointAPI R.k] [ProperCancel (Space R.k)]
    {a : ℕ} {x : Input S i a}
    (spill : Spills A B d g f i j e)
    (lo : Chamber (A.usingLabels B.D) d i j e
      ((charged R).sign (A.usingLabels B.D) d i j e))
    (hi : Chamber B g i j e ((charged R).sign B g i j e))
    (sc : (B.alcove g).Scaffold)
    (safe : (Route.ofRat f.width).Safe (orthant σ) (orthant τ))
    (C : Canvas B.D)

include spill lo hi sc

include safe in
theorem Spills.estimate (x : Input S i a) :
    ∃ (t : RateTag) (r K : ℝ), t.j = j ∧ 0 < r ∧ 0 ≤ K ∧
      ∀ {F : Matinee (B.alcove g)}, F.Valid →
      ∀ {z u l m s}, Box (orthant τ) (rx f.width 1) r z u l m s →
        ∀ y, ‖runeAt u l (feature C ((charged R).sign B g i j e) F (MarkCH.inject C.rep x y))‖ ≤
          K * (rateCap t l.length F.dim r m s * F.mass z) * ‖y‖ := by
  obtain ⟨_,p,k⟩ := lo.supply x
  obtain ⟨u,rfl⟩ := Plan.paid_iff.mp p
  obtain ⟨v,_,⟨l⟩⟩ := spill u
  have one : (orthant σ).Pos 1 := orthant_pos.mpr (fun _ => zero_lt_one' ℝ)
  obtain ⟨t,r,jt,c⟩ := k 1 one
  have fy := hi.fine v.paid
  obtain ⟨K,pos,cr⟩ := (hi.valid _ _ v.paid).credit sc fy
  refine ⟨t,r,K,jt,c.pos,pos,?_⟩
  intro F z _ _ _ _ _ bx y
  rw [hi.feature_inject C z v.paid]
  exact (hi.screen z v.paid).estimate_credit C fy sc (safe.nn one.nn)
    (cr (l.carries c)) bx y

variable
    {M : Matinee ((A.usingLabels B.D).alcove d)} {G : ℕ → Matinee (B.alcove g)}
    (mv : M.Valid) (gv : ∀ n, (G n).Valid)
    {k : ℝ} (cross : Matinee.Pan f.call f.width k M G)
include mv gv cross

lemma Spills.pan_step (x : Input S i a) (y) :
    Tendsto (fun n => watch (.ofRat f.width)
      (feature C ((charged R).sign B g i j e) (G n)
        (MarkCH.inject C.rep x (C.embark y))))
      UFrame.omega.f
      (𝓝 ((k : ℂ) • feature (A := A.usingLabels B.D) C ((charged R).sign (A.usingLabels B.D) d i j e) M
        (MarkCH.inject C.rep x (C.embark y)))) := by
  obtain ⟨_,p,-⟩ := lo.supply x
  obtain ⟨u,rfl⟩ := Plan.paid_iff.mp p
  obtain ⟨v,m,⟨l⟩⟩ := spill u
  obtain ⟨P,c,rfl,a⟩ := Offer.exists_menu (lo.fine p) y
  have b := m a
  have := sc.ample
  obtain ⟨X,h,s⟩ := (sc.active.and (b.serves (hi.valid _ _ v.paid) sc)).exists
  obtain ⟨s⟩ := s h
  have t := (lo.screen mv p).pan C cross a (l.serve a.test s) c
  have e (n) := hi.feature_menu C (gv n) v.paid b s c
  erw [lo.feature_inject (A := A.usingLabels B.D) C mv p]
  refine t.congr' (.of_forall fun n => congrArg _ ((l.samePlate a.test s c _).trans (e n).symm))

include safe

theorem Spills.pan
    {D : ℕ} (deg : ∀ n, (G n).dim = D)
    (mass : ∀ ⦃z⦄, z ∈ (orthant σ).ctube →
      ∃ c : ℝ, Tendsto (fun n => (G n).mass (Route.ofRat f.width z))
        UFrame.omega.f (𝓝 c)) (z) :
    Tendsto (fun n => watch (.ofRat f.width)
        (feature C ((charged R).sign B g i j e) (G n) z))
      UFrame.omega.f
      (𝓝 ((k : ℂ) • feature (A := A.usingLabels B.D) C ((charged R).sign (A.usingLabels B.D) d i j e) M z)) := by
  refine Channel.pan_series (f := f) C lo mv deg mass _ safe ?_
    (fun _ _ => feature_degree ..) (spill.pan_step lo hi sc C mv gv cross) z
  intro a x
  obtain ⟨t,r,K,-,-,-,k⟩ := spill.estimate lo hi sc safe C x
  exact ⟨t,r,K,fun bx n => k (gv n) bx⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT

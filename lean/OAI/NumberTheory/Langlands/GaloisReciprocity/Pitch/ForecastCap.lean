module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Reading
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Soft
import OAI.NumberTheory.Langlands.RankedScoreGrid
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Frame.CloseOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Scene.Sound.SceneOps

/-!
# Clipping readings
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

open Filter _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Frame

lemma clip_opp {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    {X Y : Score2 L} (e : X + Y = 0) {r : ℝ} (hr : 0 ≤ r) :
    clip r X + clip r Y = 0 := by
  have x := X.toScore.realizes_fst Y
  have y := X.toScore.realizes_snd Y
  let G := X.toScore.pairGrid Y
  have eq := ((x.add y).eq_iff G.realizes_zero).mp (congrArg Score2.toScore e)
  have xc := (x.inf (G.realizes_constant r)).sup (G.realizes_constant (-r))
  have yc := (y.inf (G.realizes_constant r)).sup (G.realizes_constant (-r))
  apply Score2.toScore_injective
  apply ((xc.add yc).eq_iff G.realizes_zero).mpr
  filter_upwards [eq] with z hz
  grind

def Reading.clipAt {g : Geo} {A} (t : Reading g A) (r : ℝ) : Reading g A :=
  ⟨t.B, clip r t.D, fun τ => clip r (t.hot τ), fun τ => clip r (t.cold τ)⟩

namespace Forecast

open Analysis.Langlands

variable {I : Type} {U : UFrame I} {s : Frame U} {g : I → Geo} {A B : I → Alphabet}
    {κ : I → Type} [∀ i, Fintype (κ i)]
    {R : I → ℝ}

lemma reclip (X : ∀ i, Stage (g i).S (κ i) (A i))
    (hs : ∀ᶠ i in U.f, (X i).Sound)
    (p : s.Sized (fun i => (X i).point))
    (a : ∀ i, κ i → Ray (g i))
    (r0 : ∀ i, 0 ≤ R i) (r : Moderate s.M (U.cls R))
    (D : ∀ i, (g i).S.Flag (B i))
    (F : ∀ i, Ray (g i) → (g i).S.Flag ((A i).prod (B i)))
    (d : s.Soft R D) (f : ∀ τ : ∀ i, Ray (g i), s.Soft R (fun i => F i (τ i))) :
    let j := U.cls fun i => (X i).cost (D i) (F i ∘ a i)
    let j' := U.cls fun i => (X i).cost (clip (R i) (D i))
      (fun u => clip (R i) (F i (a i u)))
    s.CostLE j j' ∧ s.CostLE j' j := by
  have bc : s.Close (fun i => (X i).base (D i)) (fun i => (X i).base (clip (R i) (D i))) :=
    Close.adjoin .rfl d.close_clip
  have bs := p.adjoin (d.tame r).sized
  let g₀ i := (X i).draw (F i ∘ a i)
  let g₁ i := (X i).draw (fun u => clip (R i) (F i (a i u)))
  have gs : s.Sized g₁ :=
    Tame.sized ⟨R,r,Soft.of_inRange
      (hs.mono fun i hi => hi.draw_inRange fun _ => clip_range (r0 i) _)⟩
  have gc : s.Close g₀ g₁ := by
    let δ (i) (τ : Ray (g i)) := dist (F i τ) (clip (R i) (F i τ))
    have aux (i) : ∃ τ, ∀ u, δ i (a i u) ≤ δ i τ := by
      cases isEmpty_or_nonempty (κ i)
      · exact ⟨fun _ => (g i).C.tag 1, isEmptyElim⟩
      · obtain ⟨u,hu⟩ := Finite.exists_max (δ i ∘ a i)
        exact ⟨a i u,hu⟩
    choose τ max using aux
    apply (f τ).close_clip.of_dist_le
    filter_upwards [hs] with i hi
    exact hi.dist_draw_le _ _ dist_nonneg (fun u _ => max i u)
  exact ⟨(bc.symm.hp gc.symm (bs.close bc) gs).neg, (bc.hp gc bs (gs.close gc.symm)).neg⟩

lemma radius {t : ∀ i, Reading (g i) (A i)} (h : s.Clear t)
    (r : Moderate s.M (U.cls R)) :
    ∃ T, U.cls R ≤ U.cls T ∧ Moderate s.M (U.cls T) ∧ (∀ i, 0 ≤ T i) ∧
      s.Soft T (fun i => (t i).D) ∧
      (∀ τ : ∀ i, Ray (g i), s.Soft T (fun i => (t i).hot (τ i))) ∧
      (∀ τ : ∀ i, Ray (g i), s.Soft T (fun i => (t i).cold (τ i))) := by
  obtain ⟨q,mq,d⟩ := h.tame
  obtain ⟨p,mp,f⟩ := h.hot
  obtain ⟨n,mn,k⟩ := h.cold
  let z := |U.cls R| + |U.cls q| + |U.cls p| + |U.cls n|
  let T i := |R i| + |q i| + |p i| + |n i|
  have e : U.cls T = z := by unfold z T; ultra with i; rfl
  refine ⟨T,?_,e.symm ▸ ((r.abs.add mq.abs).add mp.abs).add mn.abs,
    fun i => by unfold T; positivity, d.mono ?_, fun _ => (f _).mono ?_,
    fun _ => (k _).mono ?_⟩
  all_goals
    unfold T; ultra with i
    grind

private lemma cast_pair {u v x y} (h : s.CostLE x y) (k : s.CostLE y x)
    (e : u = x) (f : v = y) : s.CostLE u v ∧ s.CostLE v u := by rw [e,f]; exact ⟨h,k⟩

lemma cap
    {y : ∀ i, (g i).F.board.Flag (A i)} {k : ∀ i, Skyview (g i)}
    (sound : ∀ᶠ i in U.f, (k i).Sound)
    (w : Window) (good : ∀ᶠ i in U.f, (g i).K.good w.p)
    (yr : ∀ᶠ i in U.f, (y i).InRange (-R i) (R i)) (r : Moderate s.M (U.cls R))
    {t : ∀ i, Reading (g i) (A i)} (h : s.Clear t) (b : Box) :
    ∃ T ε, U.cls R ≤ U.cls T ∧ Moderate s.M (U.cls T) ∧ (∀ i, 0 ≤ T i) ∧
      Negligible s.M (U.cls ε) ∧ (∀ i, 0 ≤ ε i) ∧
      ∀ᶠ i in U.f, ∀ c j, |(t i).price (y i) (k i w c) j -
        ((t i).clipAt (T i)).price (y i) (k i w c) j| ≤ ε i := by
  obtain ⟨T,le,mT,pT,d,p,n⟩ := radius h r
  let F i (x : Box × ℤ) := (t i).price (y i) (k i w x.1) x.2
  let G i (x : Box × ℤ) := ((t i).clipAt (T i)).price (y i) (k i w x.1) x.2
  have both (x : I → Box × ℤ) :
      s.CostLE (U.cls fun i => F i (x i)) (U.cls fun i => G i (x i)) ∧
      s.CostLE (U.cls fun i => G i (x i)) (U.cls fun i => F i (x i)) := by
    let A' i := k i w (x i).1
    let X i := (A' i).stage (y i)
    let a i := (A' i).rays (x i).2
    have hs : ∀ᶠ i in U.f, (X i).Sound :=
      (sound.and good).mono fun _ hi => (hi.1 w hi.2 _).sound
    have pt : s.Sized (fun i => (X i).point) :=
      Tame.sized ⟨R,r,Soft.of_inRange
        (yr.mono fun i hi => (A' i).reduce.flag_inRange hi)⟩
    have l := reclip X hs pt a pT mT _ (fun i => (t i).hot) d p
    have r' := reclip X hs pt a pT mT _ (fun i => (t i).cold) d n
    refine cast_pair (l.1.add r'.1) (l.2.add r'.2) ?_ ?_ <;> ultra with i <;> rfl
  have : Nonempty (Box × ℤ) := ⟨(b,0)⟩
  obtain ⟨u,nu,pu,leu⟩ := uniform_cost F G (P := fun _ _ => True)
    (fun x _ => (both x).1)
  obtain ⟨v,nv,pv,lev⟩ := uniform_cost G F (P := fun _ _ => True)
    (fun x _ => (both x).2)
  have sum : U.cls (u+v) = U.cls u + U.cls v := by ultra with i; rfl
  refine ⟨T, u + v, le, mT, pT, sum.symm ▸ nu.add nv, fun i => add_nonneg (pu i) (pv i), ?_⟩
  filter_upwards [leu,lev] with i h₁ h₂ c j
  change |F i (c,j) - G i (c,j)| ≤ u i + v i
  rw [abs_le]; constructor <;> linarith [pu i,pv i,h₁ (c,j) trivial,h₂ (c,j) trivial]

end Forecast
end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

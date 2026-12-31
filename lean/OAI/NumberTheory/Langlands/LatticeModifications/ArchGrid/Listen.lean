module

public import OAI.NumberTheory.Langlands.LatticeModifications.ArchGrid.Scatter
public import OAI.NumberTheory.Langlands.LatticeModifications.Length
public import OAI.NumberTheory.Langlands.LatticeModifications.Tuned
import OAI.NumberTheory.Langlands.LatticeModifications.TrajBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Period.Basic
import OAI.NumberTheory.Langlands.CAT0BusemannCocycles
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
# Probe through a frame change

Detect a target trajectory against its warped competitors. We keep
the result in Busemann form and estimate the norm of the detecting
direction. Uniform in duration through which the target environment
bounds. The probe need not be on the original label (scratch padding).

Same cooling-direction idea as in the negative tests. Here we
don't need control against non-separated competitors. We'll read this
gap directly as a squared-distance advantage at a shifted test point
that also scales with the duration.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.ArchGrid

open EN Compression Traj Real Matrix
open scoped Matrix.Norms.Operator

structure Listener (m : Micro) (ι : Type) [Fintype ι] [DecidableEq ι] (s B γ : ℝ) : Prop where
  scale : 0 < s
  range : Range m s m.coarse B
  gap : 0 < γ
  soot : 5 * m.soot * m.lg ^ 10 ≤ γ / 8
  blur : m.detBlur ≤ m.smoke * (100*m.coarse)
  law : ∃ D C K, Volumes ι B D ∧ m.lg^11 + m.lg^12 + C ≤ (m.lg^10)^2 ∧
    Accuracy K (m.lg^220) m.smoke ∧
    DetectorLaws (Nat.card ι) D γ (γ/4) C K

def CoolLaw : Prop :=
  ∀ (H : Geo finiteKit) {M N} (p : Piece M N),
    dist (coolDir H p) 0 ^ 2 = rate H N

variable {m : Micro} {ι : Type} [Fintype ι] [DecidableEq ι]
  {p : Nat.Primes} {M : Lab finiteKit} {s B γ : ℝ}
  {K : LabelKit} {R : RateAtlas K} {H : Geo K} {Q : Choir R H p}
  {v : Msg ι Unit M} {w : PosReal}

private lemma bigger {E : Env p ι} {b} (h : E.Thick b) (h' : b ≤ m.coarse) :
    E.Thick m.coarse := ⟨h.top.mono h', h.bot.mono h'⟩

private lemma error {P : Lab finiteKit} (c : Listener m ι s B γ)
    (ξ : Tits (State (H.pull (R w)) (M.prod P))) (hb : dist ξ 0 ≤ √w * m.lg ^ 10)
    (v : Msg ι Unit M) {T : Traj p ι} (h : Q.InTune m v T)
    {t : ℝ} (ht : 0 ≤ t) :
    |ξ.busemann 0 ((Q.sing m v T).point t w ⊗ₑ 0) -
      ξ.busemann 0 (played (Q.model w) v T.Λ T.M t ⊗ₑ 0)| ≤ γ / 8 * t * w := by
  have wp := w.property
  rw [ξ.busemann_sub]
  refine (ξ.abs_busemann ..).trans ?_
  have e (x y : State (H.pull (R w)) M) :
      dist (y ⊗ₑ (0 : State _ P)) (x ⊗ₑ 0) = dist x y := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [dist_tens_sq,dist_comm]
    simp
  rw [e]
  refine (mul_le_mul (h.error w ht) hb dist_nonneg (by positivity)).trans ?_
  calc
    _ = 5 * m.soot * m.lg ^ 10 * t * √w ^ 2 := by ring
    _ ≤ _ := by
      rw [sq_sqrt wp.le]
      gcongr
      exact c.soot

variable [ShellBaseAPI]

private lemma cost (hq : Q.Valid) (hf : Resonant m) (hv : Ripe m v) (w : PosReal)
    (E : Env p ι) (he : E.Thick m.coarse) (hok : E.Ok) :
    volumeTerm v E.dest.J0 ≤ m.lg^11 + m.lg^12 := by
  let F : Env p ι := ⟨E.Λ,E.b,E.b⟩
  unfold Env.dest
  rw [Period.mark_J0 _ hok]
  change volumeTerm v F.dest.J ≤ _
  rw [F.volumeTerm_eq hv.valid]
  have b := (hf.shell (hq.player w) hv).thick_base
    (show F.Thick m.coarse from ⟨he.bot,he.bot⟩)
  linarith [hv.weight.2,(abs_le.mp b).1]

variable {d : ℕ} [Nonempty (Fin d)] [Nonempty ι] {dst src : Fin d → ι}

theorem listen (cool : CoolLaw) (c : Listener m ι s B γ)
    (hq : Q.Valid) (hf : Resonant m) (hv : Ripe m v)
    (hs : v.smooth = none) (hσ : v.σ = fun _ => m.detBlur)
    (w : PosReal) (E : Env p ι) (he : E.Thick B) (hok : E.Ok) :
    ∃ (P : Lab finiteKit) (ξ : Tits (State (H.pull (R w)) (M.prod P))),
      dist ξ 0 ≤ √w * m.lg ^ 10 ∧
      ∀ {A : GL ι ℝ} {z}, Dial m (toll B) dst src s z A → sep m ≤ ‖z‖ →
        ‖(A⁻¹).val - 1‖ ≤ toll B →
        ∀ {T U : Traj p ι}, T.Sane → U.Sane → Q.InTune m v T → Q.InTune m v U →
        ∀ {t}, 0 ≤ t → E.Bounds T t → T.See U A t →
        ξ.busemann 0 ((Q.sing m v U).point t w ⊗ₑ 0) + γ/2 * t * w ≤
        ξ.busemann 0 ((Q.sing m v T).point t w ⊗ₑ 0) := by
  obtain ⟨D,C,_,vol,budget,acc,law⟩ := c.law
  have thick := bigger he ((le_mul_of_one_le_left c.range.pos.le (by norm_num)).trans c.range.tall)
  obtain ⟨P,N,q,hn,test⟩ := law le_rfl acc le_rfl (hf.patch hv hok thick) hs hσ
    m.detBlur_pos c.blur
  have wp := w.property
  let ξ := coolDir (H.pull (R w)) q
  have size : dist ξ 0 ≤ √w * m.lg ^ 10 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [cool, (hq.good w).rate, mul_pow, sq_sqrt wp.le]
    exact mul_le_mul_of_nonneg_left
      (hn.trans ((add_le_add (cost hq hf hv w E thick hok) le_rfl).trans budget)) wp.le
  refine ⟨P,ξ,size,?_⟩
  intro A z ha hz hi T U ht hu tuned tuned' t h0 hb see
  obtain ⟨F,bounds,thick',separated⟩ :=
    transport c.range c.scale vol ha hz hi he hb hu see
  have patch := hf.patch hv bounds.ok (bigger thick' c.range.tall)
  have plays := (hf.shell (hq.player w) hv).toPlayLaws
  have e := (abs_le.mp (error c ξ size v tuned h0)).1
  have f := (abs_le.mp (error c ξ size v tuned' h0)).2
  rw [← hb.eq, plays.played_eq _ hv.valid h0 hb.bounds] at e
  rw [← bounds.eq, plays.played_eq _ hv.valid h0 bounds.bounds] at f
  obtain ⟨probe,check⟩ := test (hq.good w) t
  have a := probe _ (plays.caps E h0 hb.bounds)
  have b := (check patch.mark _ (plays.caps F h0 bounds.bounds)).2 separated
  rw [plays.calLen_point hv.valid h0 hb, ht.mean] at a
  rw [plays.calLen_point hv.valid h0 bounds, hu.mean] at b
  unfold Env.point at a b
  unfold Env.run at e f
  linarith

end OAI.NumberTheory.Langlands.LatticeModifications.ArchGrid

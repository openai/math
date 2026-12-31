module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.SlideMass
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.SlideStay

/-! # Clearance along shortening legs -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AlgebraicGeometry.Langlands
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
variable {c : Alto B i} {V : Finset c.K.Places} {e : ℝ}
    {t : Fin d → ℝ} (s : c.chart.Slide ct U V e)

noncomputable def advance (c : Alto B i) (t : Fin d → ℝ) (w) (l : ℝ) :=
  Cone.step i.val t 1 (c.mass w * l)

variable {cr : Y.Crest ct}

include T in
lemma Desk.slide_pass (k : Desk P Z B N) (v : Atrium H)
    (correct : cr.Correct P)
    (ht : N.Level i.val t)
    (bow : ∀ n, Bowed (s.x n) t)
    (w : c.K.Places) (wV : w ∈ V) (h : Mist.Focus U F c.K s.β w)
    {ℓ : I → D.Stone} {y : I → C.Framed} {z : I → F.Vec σ}
    (event : ∀ᶠ n in U.f, ℓ n ∈ c.b.event r)
    (friend : ∀ᶠ n in U.f, cr.friend (s.x n) (s.z n) (ℓ n) (y n) (z n))
    {q} (qn : q ∈ B) (g : I → (q.A ⟶ F.ring))
    (hit : ∀ᶠ n in U.f, q.point (g n) = ct.pt (ℓ n) (y n) (z n))
    (tube : ∀ᶠ n in U.f, q.point (g n) ∈ Z) :
    ∀ᶠ n in U.f, ∀ j,
      q.sight (g n) j ≤ Real.exp (-advance c t w ((s.x n).Γ.leg w (Berk.pt (s.z n))) j) := by
  let f := family g ≫ U.ult _
  have rep : U.Rep (q.point f) (fun n => q.point (g n)) :=
    ((rep_affine (a := f) (as := g)).mpr (fun _ => rfl)).app (ofPoint q.x)
  have a := correct s T (.focus w wV h) event friend (rep.congr hit)
  obtain ⟨_,⟨b,e₁,e₂,_⟩,_⟩ := a.connects
  have eq : P.tgt.app b = q.point (f ≫ T.vW) := by
    rw [Face.point,Space.map_comp]; exact e₂
  obtain ⟨_,tw,_⟩ := k.guard _ c.bank _ qn b (s.coord T) (f ≫ T.vW)
    _ e₁ eq (tint_ultra T q.x g _ (fun _ => rfl) tube) T.w_vClosed
  obtain ⟨_,_,stay,coeff⟩ := slide_stay T s ht bow
  refine stay_step ht stay tw coeff (fun n => q.values (g n)) ?_
    (p := fun n => c.mass w * (s.x n).Γ.leg w (Berk.pt (s.z n))) ?_ ?_
  · exact fun j => T.coarsen_eq (q.values f j)
  · have e : Tendsto (fun n => (s.x n).Γ.leg w (Berk.pt (s.z n))) U.f (𝓝 0) := by
      apply tendsto_order.2
      constructor
      · exact fun a l => .of_forall fun n => l.trans_le ((s.x n).Γ.leg_nonneg w _)
      · intro b p
        obtain ⟨c,pos,l⟩ := exists_between p
        exact (s.short c pos).mono fun n hn => (hn w wV _).trans_lt l
    simpa using e.const_mul (c.mass w : ℝ)
  · exact slide_order T s v q f w wV h a.special _ rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling

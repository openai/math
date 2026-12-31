module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Purse

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open Lab Film _root_.Filter _root_.Topology Euler Wall Wall.Ordnance
open scoped CoeffNorm

variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
    {σ τ : Type} [Finite σ] [Finite τ]
    {b : A.ChartBook σ} {d : B.ChartBook τ}
    {f : Chord A σ B τ}
    {X : A.Rig} {Y : B.Rig}
    {x : b.shelf.Active X} {y : d.shelf.Active Y}

open ChartBook

namespace Matinee.Valid
variable {F : Matinee b} (v : F.Valid)

def Validates (u : b.Prices) (p : MvPolynomial σ ℂ) :=
  ∀ s : b.Spot → ℂ, u = s → ∀ᶠ X : A.Rig in atTop, ∀ x : b.shelf.Active X,
    v.kiosk x (snapshot s x) = p

lemma validates_mk (s : b.Spot → ℂ) (p)
    (h : ∀ᶠ X : A.Rig in atTop, ∀ x : b.shelf.Active X, v.kiosk x (snapshot s x) = p) :
    v.Validates s p := by
  intro t e
  filter_upwards [h,snapshot_eq e.symm] with X g i x
  rw [i,g]

/-- Redemption of prices. Arbitrary extension, only used on purse. -/
def redeem : b.Prices →ₗ[ℂ] MvPolynomial σ ℂ :=
  Classical.epsilon fun l => ∀ u ∈ b.purse, v.Validates u (l u)

variable (sb : b.Scaffold)
include sb

lemma unique {z u w} (h : v.Validates z u) (g : v.Validates z w) : u = w := by
  let := sb.ample
  induction z using Germ.inductionOn with | _ s =>
  obtain ⟨_,x,e,k⟩ := (sb.active.and ((h s rfl).and (g s rfl))).exists
  exact (e x).symm.trans (k x)

lemma redeemed : ∀ u ∈ b.purse, v.Validates u (v.redeem u) := by
  have dup (u : b.purse) : ∃ p, v.Validates u p := by
    obtain ⟨u,hu⟩ := u
    induction u using Germ.inductionOn with | _ s =>
    obtain ⟨_,x,e⟩ := purse_watch sb s hu
    exact ⟨_,v.validates_mk _ _ (e.mono fun _ k y => k y v)⟩
  choose p hp using dup
  let l : b.purse →ₗ[ℂ] MvPolynomial σ ℂ := {
    toFun := p
    map_add' := by
      rintro ⟨u,hu⟩ ⟨w,hw⟩
      refine v.unique sb (hp _) ?_
      induction u using Germ.inductionOn with | _ s =>
      induction w using Germ.inductionOn with | _ t =>
      refine v.validates_mk (s + t) _ ?_
      filter_upwards [hp ⟨_,hu⟩ s rfl,hp ⟨_,hw⟩ t rfl] with X g k x
      rw [← g x,← k x,← map_add]
      rfl
    map_smul' := by
      rintro c ⟨u,hu⟩
      refine v.unique sb (hp _) ?_
      induction u using Germ.inductionOn with | _ s =>
      refine v.validates_mk (c • s) _ ?_
      filter_upwards [hp ⟨_,hu⟩ s rfl] with X g x
      rw [← g x,RingHom.id_apply,← map_smul]
      rfl }
  obtain ⟨g,e⟩ := l.exists_extend
  suffices ∃ g : b.Prices →ₗ[ℂ] MvPolynomial σ ℂ, ∀ u ∈ b.purse, v.Validates u (g u) from
    Classical.epsilon_spec this
  exact ⟨g,fun u h => (DFunLike.congr_fun e ⟨u,h⟩).symm ▸ hp ⟨u,h⟩⟩

end Matinee.Valid

/-- Any purse price, redemption is literal by kiosk; high enough depends
on input and price representative but uniform over matinees. -/
theorem redemption (sb : b.Scaffold) (s : b.Spot → ℂ) (hs : (s : b.Prices) ∈ b.purse) :
    ∀ᶠ X : A.Rig in atTop, ∀ x : b.shelf.Active X, ∀ {F : Matinee b} (v : F.Valid),
      v.redeem s = v.kiosk x (snapshot s x) := by
  obtain ⟨_,x,e⟩ := purse_watch sb s hs
  filter_upwards [e] with Y h y F v
  rw [h y v]
  exact v.unique sb (v.redeemed sb s hs)
    (v.validates_mk _ _ (e.mono fun _ k y => k y v))

namespace Matinee.Pan
variable {F : Matinee b} {G : ℕ → Matinee d} {k : ℝ}

/-- Arithmetic pan: redemption on the joint book, restricted to
earlier widths, limits to redemption on the earlier book. -/
theorem redeem (v : F.Valid) (w : ∀ n, (G n).Valid)
    (pan : Pan f.call f.width k F G)
    (sb : b.Scaffold) (sd : d.Scaffold)
    {p : Freight b d f} (pg : p.Good)
    {u z} (hu : u ∈ b.purse) (carry : p.Carries u z) :
    Tendsto (fun n => watch (.ofRat f.width) ((w n).redeem z))
      UFrame.omega.f (𝓝 ((k : ℂ) • v.redeem u)) := by
  have hz := carry.purse pg sb hu
  let := sb.ample
  let := sd.ample
  induction u using Germ.inductionOn with | _ s =>
  induction z using Germ.inductionOn with | _ t =>
  obtain ⟨_,x,r,m,e⟩ := (sb.active.and ((redemption sb s hu).and
    ((hu.1 s rfl).and carry.settles.more))).exists
  obtain ⟨_,y,l,g,q⟩ := (sd.active.and ((redemption sd t hz).and
    (e.and (pg.launch x)))).exists
  obtain ⟨i,n⟩ := q y
  simp_rw [l y,r x,g i n]
  exact v.pan_kiosk w pan i (m x)

end OAI.NumberTheory.Langlands.LatticeModifications.Matinee.Pan

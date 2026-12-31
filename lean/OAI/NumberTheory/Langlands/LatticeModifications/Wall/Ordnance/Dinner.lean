module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Menu

/-!
# Dinner: common comparison and cost for menus

A duet rule gives common adequate sector sets, and termwise comparisons
on sufficiently refined active rigs of the joint chart. Menus on both
sides are loaded using the indicated chords for this comparison. This
works on a spanning family of plaquettes as fine as required.

The chamber buffer estimate applies to an entire menu
simultaneously—e.g. user-chosen coefficients may vary with rig or
with the point or object being measured.
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace Ordnance

open AG Lab Filter Plaques

variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
    {σ τ ρ : Type} [Finite σ] [Finite τ] [Finite ρ]

namespace Duets

variable {b : B.ChartBook ρ}
    {f : Chord (A.usingLabels B.D) σ B ρ} {g : Chord B τ B ρ}
    {m : Interval} {u : (A.usingLabels B.D).Offer σ} {v : B.Offer τ}

theorem ribbon (d : Duets A b f g m u v) (q : b.Scaffold) :
    ∃ (k : ℤ) (s : Finset ℤ), ∃ p, AfterFine B.D p ∧
      ∀ P : B.D.Batch, (∀ i, p (P.V i) (P.plaque i)) →
      u.Menu P s 0 ∧ v.Menu P s k ∧
      ∀ᶠ Y : B.Rig in atTop, ∀ h : b.shelf.Active Y,
        ∃ (a : u.Serve P s 0 f b h) (a' : v.Serve P s k g b h),
          ∀ i, m.hears _ (a i).load (a' i).load := by
  obtain ⟨k,ok⟩ := d
  let s := u.sectors ∪ v.sectors.image (· - k)
  refine ⟨k,s,_,ok, fun P t => ⟨⟨fun i => (t i).1,?_⟩,⟨fun i => (t i).2.1,?_⟩,?_⟩⟩
  · simp only [add_zero, Finset.image_id', s]
    exact Finset.subset_union_left
  · intro δ hm
    exact Finset.mem_image.mpr ⟨_,Finset.mem_union_right _
      (Finset.mem_image_of_mem (· - k) hm),sub_add_cancel ..⟩
  · have du (i : P.I × s) : Duet b f g m (u.request P s 0 i) (v.request P s k i) := by
      simpa only [Offer.request,add_zero] using (t i.1).2.2 i.2
    filter_upwards [eventually_all.mpr fun i => (du i).runs q] with Y hi
    intro h
    choose a a' e using fun i => hi i h
    exact ⟨a,a',e⟩

theorem paired (d : Duets A b f g m u v) (q : b.Scaffold) (z) :
    ∃ (k : ℤ) (s : Finset ℤ) (P : B.D.Batch), ∃ c, P.step c = z ∧
      u.Menu P s 0 ∧ v.Menu P s k ∧
      ∀ᶠ Y : B.Rig in atTop, ∀ h : b.shelf.Active Y,
        ∃ (a : u.Serve P s 0 f b h) (a' : v.Serve P s k g b h),
          ∀ i, m.hears _ (a i).load (a' i).load := by
  obtain ⟨k,s,p,e,t⟩ := d.ribbon q
  obtain ⟨P,c,h,r⟩ := e.batch z
  exact ⟨k,s,P,c,r,t P h⟩

end Duets

namespace Offer

private def printRow (w : A.Offer σ) (b : A.ChartBook σ)
    (P : A.D.Batch) (s : Finset ℤ) (k : ℤ) (i : P.I) (t : b.Spot) :=
  (↑(R.Haar.real (P.V i)) : ℂ) •
    ∑ δ : s, (w.request P s k (i,δ)).report t

/-- Cost control on whole menus using unit caps.
On every sufficiently refined rig simultaneously for *all* meters,
their caps at t/r and all coefficients. -/
def Rate (w : A.Offer σ) (b : A.ChartBook σ) (t : RateTag) (r K : ℝ) :=
  ∀ ⦃P s k⦄, w.Menu P s k →
    ∀ᶠ Y : A.Rig in atTop, ∀ ⦃h : b.shelf.Active Y⦄ (a : w.House P s k b h)
      (u : Meter (b.q Y)) (C), u.Cap t r C →
      ∀ c, ‖plate a c u.eval‖ ≤ K*C*‖P.step c‖

theorem Valid.rate {w : A.Offer σ} {b : A.ChartBook σ}
    (v : w.Valid b) (g : b.Scaffold) (e : AfterFine A.D w.CanTest)
    {j} (issued : w.Issued j) :
    ∃ (t : RateTag) (r K : ℝ), t.j = j ∧ 0 < r ∧ 0 ≤ K ∧ w.Rate b t r K := by
  obtain ⟨t,r,K,jt,hr,hK,h⟩ := v.buffer e g issued
  refine ⟨t,r,K,jt,hr,hK, ?_⟩
  intro P s k m
  let rows i := (A.D.plaques.bit (P.small i),printRow w b P s k i)
  have germ i : w.fare b (A.D.plaques.bit (P.small i)) = printRow w b P s k i := by
    let x (δ : s) : b.Spot → ℂ := (w.request P s k (i,δ)).report
    rw [m.row v g e]
    have hsum : ∑ δ : s, (w.request P s k (i,δ)).ask b =
        ((∑ δ, x δ) : b.Spot → ℂ) := (map_sum (Germ.coeAddHom b.season) x _).symm
    rw [hsum, show printRow w b P s k i =
        (↑(R.Haar.real (P.V i)) : ℂ) • ∑ δ, x δ by
      funext; rw [Pi.smul_apply, Finset.sum_apply]; rfl]
    rfl
  filter_upwards [(ChartBook.in_season _).mp (h _ (Set.finite_range rows) (by
    rintro _ ⟨i,rfl⟩; exact germ i))] with Y hi
  intro y a u C cap c
  obtain ⟨F,n,hF⟩ := hi y u
  rw [← m.see v a u]
  let l : b.Spot := ⟨Y,y,u⟩
  have fi i : printRow w b P s k i l =
      F (A.D.plaques.launch (A.D.plaques.bit (P.small i))) :=
    (hF _ (Set.mem_range_self i)).symm
  have hp : w.printed b P s k c l = F (A.D.plaques.launch (P.step c)) := by
    rw [printed,Fintype.sum_prod_type]
    simp only [Setting.Batch.step,Setting.Batch.factors,map_sum,map_smul, ← fi,printRow,
      mul_smul,Finset.smul_sum]
  rw [hp]
  exact (F.le_opNorm ..).trans (mul_le_mul_of_nonneg_right (n C cap) (norm_nonneg _))

end Offer
end Ordnance
end OAI.NumberTheory.Langlands.LatticeModifications.Wall

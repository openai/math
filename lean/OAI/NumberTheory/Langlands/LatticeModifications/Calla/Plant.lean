module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mission
public import OAI.NumberTheory.Langlands.LatticeModifications.Fitting
public import OAI.NumberTheory.Langlands.LatticeModifications.Morn

/-!
# Static one-face point job
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Calla

open Supply Filter

set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] {B : Backdrop}
  {o : Outpost B} {l : S.Scope o.p} {W : WireSys B.N} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}

structure Plant (o : Outpost B) (l : S.Scope o.p) (W : WireSys B.N) (y : ℕ → S.QuakeShape) where
  turn : W.Emb o.sys
  j : ℕ
  t : Terrain l y
  f : Face
  blot : Blot S
  pose : (t.venue.quake j).String false

namespace Plant
variable (p : Plant o l W y)

abbrev fleck (I : Type) : Fleck (fun _ : I => p.t.venue) p.j :=
  ⟨p.blot, fun _ => some p.pose⟩

def Opens (x : l.RootDay (y p.j)) : Prop :=
  p.blot.Reads x ∧ ∃ d : ℝ, 0 < d ∧ Tags.String.Synch d x p.pose

structure Valid : Prop where
  slots : p.f.slots = {p.j}
  fits : Terrain.Fits p.f p.t
  ordinary : (y p.j).Ordinary
  native : S.clock.Native o.p ((y p.j).order false) p.blot.w
  reads : ∃ x, p.Opens x

structure Hub (b : Col) : Prop where
  slot : b.1 = p.j
  fits : Terrain.Fits (insert b p.f) p.t
  speed (i) : S.clock.speed (p.t.colors b) (.inl i) = p.blot.w (.inl i)

/-- Live yaw (assumed positive separately): the same color compactum is available
on the entire face. -/
def Live (D : Daylight S) (a : ℝ) (A : Badges) : Prop :=
  ∃ x K R,
    p.Opens x ∧ Daylight.Compact o.p (y p.j) K ∧ (∀ i ∈ p.f, p.t.colors i ∈ K) ∧
    0 < R ∧ (∀ i, R ≤ p.blot.w i) ∧ a < D.aperture x K R A

variable {p} {D : Daylight S} {a : ℝ} {A : Badges}

lemma Opens.first {x} (h : p.Opens x) : (p.fleck I).FirstLight U x :=
  let ⟨r,d,j,e⟩ := h
  ⟨r,d,j, Eventually.of_forall fun _ => ⟨p.pose,rfl,e⟩⟩

lemma Live.mono (h : p.Live D a A) {C} (s : A ⊆ C) : p.Live D a C := by
  obtain ⟨x,K,R,op,k,c,r,w,g⟩ := h
  refine ⟨x,K,R,op,k,c,r,w, g.trans_le ?_⟩
  unfold Daylight.aperture
  refine mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg s fun b _ _ => ?_) ?_
  · exact_mod_cast b.pos.le
  · exact mul_nonneg (D.pos ..).le r.le

/-- Static eligibility. -/
lemma Valid.morn (v : p.Valid) {z} (on : Terrain.On U p.f A z) (ne : A.Nonempty)
    (mild : ∀ b ∈ A, b.exp < 1) (live : p.Live D a A) :
    ∃ b, a < b ∧ D.Morn U (fun _ => p.t) p.t z A (p.fleck I) b := by
  obtain ⟨x,K,R,op,k,c,r,w,g⟩ := live
  refine ⟨_,g, ?_,on.flight,v.ordinary,?_,mild,v.native,
    x,K,R,op.first,k,fun _ hb => c _ (on.col hb),r,w,le_rfl⟩
  · exact (v.fits.mono on.face).legal.climate (Eventually.of_forall fun _ => rfl)
  · have h := on.slots
    rw [v.slots] at h
    refine Finset.Subset.antisymm h (Finset.singleton_subset_iff.mpr ?_)
    obtain ⟨b,hb⟩ : A.slots.Nonempty := ne.image _
    exact (Finset.mem_singleton.mp (h hb)) ▸ hb

end Plant
end OAI.NumberTheory.Langlands.LatticeModifications.Calla

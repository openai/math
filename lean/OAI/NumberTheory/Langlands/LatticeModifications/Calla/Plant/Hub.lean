module

public import OAI.NumberTheory.Langlands.LatticeModifications.Calla.Seed
public import OAI.NumberTheory.Langlands.LatticeModifications.Calla.Plant.Sprout
import OAI.NumberTheory.Langlands.LatticeModifications.Hubcap

/-!
# To obtain sprouts, one may assume a hub is present
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Calla

open Supply _root_.Filter

set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] {B : Backdrop}
  {o : Outpost B} {l : S.Scope o.p} {W : WireSys B.N} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}

namespace Plant

variable {p : Plant o l W y} {D : Daylight S} {A : Badges}

lemma Edit.live (e : p.Edit) {a : ℝ} (h : p.Live D a A) : e.plant.Live D a A := by
  obtain ⟨x,K,R,g,k,c,r,u,v⟩ := h
  refine ⟨x,K,R,g,k,fun i hi => ?_,r,u,v⟩
  change e.colors i ∈ _
  rw [e.colors_eq i hi]
  exact c i hi

lemma Edit.valid (e : p.Edit) (v : p.Valid) (fits : Terrain.Fits p.f e.plant.t) :
    e.plant.Valid :=
  ⟨v.slots, fits, v.ordinary, v.native, v.reads⟩

lemma Edit.nice (e : p.Edit) {q} (v : p.Nice D q) (fits : Terrain.Fits p.f e.plant.t) :
    e.plant.Nice D q := by
  refine ⟨e.valid v.toValid fits, ?_⟩
  intro _ _ s l pos
  obtain ⟨ne,g⟩ := v.serves s l pos
  exact ⟨ne,e.live g⟩

/- Locality as in Hubcap, with arbitrary edits off the face. -/

open Terrain

lemma Edit.unit (e : p.Edit) {w : Sigils} (s : w.forget.face ⊆ p.f) :
    e.plant.t.unit B.gears w = p.t.unit B.gears w := by
  have ratio (d : Badge) (hd : d ∈ w.forget) :
      e.plant.t.sched.ratio d = p.t.sched.ratio d := by
    have cd := e.colors_eq _ (s (Finset.mem_image_of_mem _ hd))
    simp only [Schedule.ratio, cd]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold Gears.unit
  split
  · congr 3
    exact Finset.sup'_congr _ rfl fun d hd => by simp only [ratio d (Badges.mem_atSlot.mp hd).1]
  · rfl

variable [VelocityKit.{0}]

private lemma Edit.signal (e : p.Edit) {w : Sigil} (s : w.1.col ∈ p.f)
    {Z : Finset ℕ} (P : p.t.venue.Pose Z) (m n a) :
    o.vox.signalCut m n a e.plant.t.sched P w = o.vox.signalCut m n a p.t.sched P w := by
  unfold Vox.signalCut
  split
  · refine congrArg (fun songs => o.vox.chip (m w.1) (a.bits w.1) songs 0) ?_
    funext j
    simp only [Venue.Pose.songs, Venue.Pose.site, sched, Edit.plant, e.colors_eq _ s]
    rw [e.side_eq _ s]
  · rfl

lemma Edit.rect (e : p.Edit) {w : Sigils} (s : w.forget.face ⊆ p.f)
    {Z : Finset ℕ} (P : p.t.venue.Pose Z) :
    o.vox.rect e.plant.t w P = o.vox.rect p.t w P := by
  refine o.vox.weave.tuck_congr _ _ _ fun i hi => ?_
  have d : i.1 ∈ w.forget := Finset.mem_image_of_mem _ hi
  exact e.signal (s (Finset.mem_image_of_mem _ d)) P ..

lemma Edit.record (e : p.Edit) {w : Sigils} (s : w.forget.face ⊆ p.f) :
    waxRecord o e.plant.t p.blot (some p.pose) w =
    waxRecord o p.t p.blot (some p.pose) w := by
  unfold waxRecord
  rw [PointBill.mk.injEq]
  refine ⟨rfl,e.unit s,?_,rfl⟩
  funext d
  exact Set.image_congr fun P _ => e.rect s P

lemma Edit.wax (e : p.Edit) (a) {w : Sigils} (s : w.forget.face ⊆ p.f) :
    e.plant.wax a w = p.wax a w := by
  change (fun n k => (waxRecord o e.plant.t p.blot (some p.pose) w).query a n (p.turn.app k)) = _
  rw [e.record s]
  rfl

lemma Edit.bloom (e : p.Edit) {a z} (s : A.face ⊆ p.f) :
    e.plant.Bloom a U A z → p.Bloom a U A z := by
  unfold Bloom
  have h (i) : (A.withZoom (z i)).forget.face ⊆ p.f := by simpa using s
  simp only [e.wax a (h _)]
  exact id

lemma Edit.sprout (e : p.Edit) (h : e.plant.Sprout D) : p.Sprout D := by
  intro a pos x₀
  obtain ⟨x,c,g,k⟩ := h a pos x₀
  refine ⟨x,c,g,?_⟩
  intro I U A z n t f w l
  exact e.bloom f.subset (k U A z n t f w (e.live l))

omit [VelocityKit] in
lemma Nice.hub {q} (v : p.Nice D q) :
    ∃ (e : p.Edit) (b : Col), e.plant.Nice D q ∧ b ∉ p.f ∧ e.plant.Hub b := by
  obtain ⟨x,str,sp,speed⟩ := v.native.hubcap o.p.2.pos
  obtain ⟨n,hn⟩ := Infinite.exists_notMem_finset (p.f.image Prod.snd)
  let b : Col := (p.j,n)
  have hb : b ∉ p.f := fun h => hn (Finset.mem_image_of_mem _ h)
  have fresh (i) (hi : i ∈ p.f) : i ≠ b := by rintro rfl; contradiction
  let t := p.t.peg b x
  let e : p.Edit := ⟨t.colors,t.side,fun i h => peg_color _ _ (fresh i h),
    fun i h => peg_side _ _ (fresh i h)⟩
  have hs : b.1 ∈ p.f.slots := v.slots ▸ Finset.mem_singleton_self _
  have fits : Fits (insert b p.f) t := v.fits.peg hs str sp
  refine ⟨e,b,e.nice v (fits.mono (Finset.subset_insert _ _)),hb,rfl,fits,fun i => ?_⟩
  change S.clock.speed ((p.t.peg b x).colors b) _ = _
  rw [peg_speed]
  exact speed i

lemma Nice.sprout {q} (v : p.Nice D q)
    (h : ∀ (e : p.Edit) b, e.plant.Nice D q → b ∉ p.f → e.plant.Hub b →
      e.plant.Sprout D) : p.Sprout D := by
  obtain ⟨e,b,g,n,w⟩ := v.hub
  exact e.sprout (h e b g n w)

end Plant
end OAI.NumberTheory.Langlands.LatticeModifications.Calla

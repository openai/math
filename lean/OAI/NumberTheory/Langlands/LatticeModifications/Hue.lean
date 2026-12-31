module

public import OAI.NumberTheory.Langlands.LatticeModifications.TerrainWax
public import OAI.NumberTheory.Langlands.LatticeModifications.Tender

/-!
# Recoloring a terrain outside the canvas

With venue fixed, wax and ordinary tests use colors/side only
on the word's palette.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Supply

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}

namespace Terrain

variable {t t' : Terrain l y} {A : Badges} {w : Sigils}

lemma harvest_congr (h : ∀ c ∈ A.face, t.colors c = t'.colors c) :
    t.sched.harvest A = t'.sched.harvest A := by
  refine Finset.prod_congr rfl (fun j _ => ?_)
  unfold Schedule.yield
  have e : (fun b : A.atSlot j => t.sched.color b.val.col) =
      fun b => t'.sched.color b.val.col :=
    funext fun b => h _ (Finset.mem_image_of_mem _ (Badges.mem_atSlot.mp b.prop).1)
  rw [e]

lemma unit_congr (h : ∀ c ∈ w.forget.face, t.colors c = t'.colors c)
    (q : Gears) :
    t.unit q w = t'.unit q w := by
  refine Finset.prod_congr rfl (fun j _ => ?_)
  unfold Gears.unit
  split
  · refine congrArg₂ (· * ·) (congrArg (fun x : ℝ ×ₗ ℝ => (ofLex x).2) ?_) rfl
    refine Finset.sup'_congr _ rfl (fun b hb => ?_)
    have c := h _ (Finset.mem_image_of_mem _ (Badges.mem_atSlot.mp hb).1)
    simp only [Schedule.ratio, c]
  · rfl

variable {a b : Col → S.clock.Color} {u v : Col → Bool}
  [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]

lemma rect_congr (D : Vox R p C) (g : Venue l y)
    (h : ∀ c ∈ w.forget.face, a c = b c)
    (s : ∀ c ∈ w.forget.face, u c = v c) {Z} (P : g.Pose Z) :
    D.rect ⟨a,u,g⟩ w P = D.rect ⟨b,v,g⟩ w P := by
  refine D.weave.tuck_congr _ _ _ fun i hi => ?_
  have hi' : i.1.col ∈ w.forget.face :=
    Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hi)
  unfold Vox.signalCut
  split
  · congr 1
    funext j
    simp only [Venue.Pose.songs, Venue.Pose.site, sched, h _ hi']
    rw [s _ hi']
  · rfl


variable [VelocityKit.{0}] {B : Backdrop}
  (o : Outpost B) {m : S.Scope o.p} (g : Venue m y)
  (h : ∀ c ∈ w.forget.face, a c = b c)
  (s : ∀ c ∈ w.forget.face, u c = v c)

include h s

lemma rects_congr :
    rects o ⟨a,u,g⟩ w = rects o ⟨b,v,g⟩ w := by
  funext n
  unfold rects
  simp_rw [rect_congr _ g h s]
  rfl

lemma tender_congr :
    tender o ⟨a,u,g⟩ w = tender o ⟨b,v,g⟩ w := by
  unfold tender
  rw [harvest_congr (t' := ⟨b,v,g⟩) h, unit_congr (t' := ⟨b,v,g⟩) h, rects_congr o g h s]

variable {j : ℕ} (d : Blot S) (x : Option ((g.quake j).String false))

lemma waxRecord_congr :
    waxRecord o ⟨a,u,g⟩ d x w = waxRecord o ⟨b,v,g⟩ d x w := by
  unfold waxRecord
  rw [unit_congr (t' := ⟨b,v,g⟩) h]
  simp_rw [rect_congr _ g h s]
  rfl

lemma wax_congr (yaw) :
    wax o ⟨a,u,g⟩ d x yaw w = wax o ⟨b,v,g⟩ d x yaw w := by
  unfold wax
  rw [waxRecord_congr o g h s]


end Terrain

namespace Mission

variable [GenericKit.{0}] [VelocityKit.{0}] {B : Backdrop}
  {o : Outpost B} {m : S.Scope o.p} {W : WireSys B.N}
  (x : Mission W o m y)
  {w : Sigils}
  {a : x.I → Col → S.clock.Color} {u : x.I → Col → Bool}
  (h : ∀ i, ∀ c ∈ w.forget.face, a i c = (x.terrain i).colors c)
  (s : ∀ i, ∀ c ∈ w.forget.face, u i c = (x.terrain i).side c)

include h s

lemma tender_congr :
    tender { x with terrain := fun i => { x.terrain i with colors := a i, side := u i } } w =
      tender x w := by
  unfold tender
  exact congrArg (Query.after x.U.f x.lift) (funext fun i => Terrain.tender_congr o _ (h i) (s i))

lemma wax_congr {j} (d : Blot S) (c : ∀ i, (x.terrain i).Needle j) (yaw) :
    wax { x with terrain := fun i => { x.terrain i with colors := a i, side := u i } }
      d c yaw w = wax x d c yaw w := by
  unfold wax
  exact congrArg (Query.after x.U.f x.lift)
    (funext fun i => Terrain.wax_congr o _ (h i) (s i) d (c i) yaw)

end Mission
end OAI.NumberTheory.Langlands.LatticeModifications

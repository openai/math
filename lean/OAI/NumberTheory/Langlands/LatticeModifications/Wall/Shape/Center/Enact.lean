module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Boundary
public import OAI.NumberTheory.Langlands.LatticeModifications.MintMark
import OAI.NumberTheory.Langlands.LatticeModifications.Profile.Layout
import OAI.NumberTheory.Langlands.LatticeModifications.Regular

/-!
# Exact reading of centered returns
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center

set_option autoImplicit false

open Profile

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
  (c : S.Center) (C : Scene S F) (t : Tag R.p F.K) (h : ∀ j, C.tag j = t)
  {A : Type} [CommRing A] (s : c.Charts A)
  (f : A →+* F.W) (g : c.Masks F.W)

lemma enact_lat (l : c.a.Levels) (p : c.Masks F.W) :
    (c.enact C t h l p c.i).lat = (c.mint C t h l p.1 c.i).lat := rfl

lemma enact_aux (l : c.a.Levels) (p : c.Masks F.W) (i) :
    (c.enact C t h l p c.i).aux i =
      Coset.mk F.W (Gauge.map (algebraMap F.W F.Frame) (fun _ => p.2 i) *
        (c.profile.step (.inr i)).diag t.z) :=
  Pose.play_aux l (C.tags c.i) t.z (fun _ => z_tag C t _ _ (h _)) p i

lemma smul_enact {j : R.JAll} (l : c.a.Levels) (p : c.Masks F.W) {k}
    (hk : Gauge.map (algebraMap F.W F.Frame) k = F.gauge (j c.i)) :
    j • c.enact C t h l p = c.enact C t h l ((c.a.blockBases k, 1)*p) := by
  apply c.ext
  apply Tags.String.ext
  · funext v
    rw [Scene.smul_lat, ← hk, enact_lat, enact_lat, mint_lat, mint_lat]
    change Coset.mk _ (_ * _) =
      Coset.mk F.W (c.a.face l (c.a.sendBases _ (c.a.blockBases k * p.1)) _ _)
    rw [Mosaic.left_face, map_mul, Coset.mk_mul_map]
    rfl
  · change (c.enact C t h l p c.i).aux = _
    funext i
    rw [enact_aux, enact_aux, Prod.snd_mul]
    dsimp only
    rw [one_mul]

lemma smul_face {j : R.JAll} (x : s.I → F.W) {k}
    (hk : Gauge.map (algebraMap F.W F.Frame) k = F.gauge (j c.i)) :
    j • c.face C t h s f g x =
      c.face C t h s f ((c.a.blockBases k, 1)*g) x := by
  rw [face, smul_enact _ _ _ _ _ _ hk, face, mul_assoc]

lemma enact_eq {T : Type} [CommRing T] {π : F.W →+* T} (H : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Leg t.α π)
    {l l' : c.a.Levels} {p q : c.Masks F.W}
    (hp : Pose.cast l (Pose.map π p) = Pose.cast l' (Pose.map π q)) :
    c.enact C t h l p = c.enact C t h l' q :=
  c.ext (Pose.play_eq Witt.Frame.algebraMap_injective H (show _ = t.z.val from rfl)
    (C.tags c.i) (fun _ => z_tag C t _ _ (h _)) hp)

lemma face_eq {T : Type} [CommRing T] {π : F.W →+* T} (H : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Leg t.α π)
    {x y : s.I → F.W} (he : ∀ i, π (x i) = π (y i)) :
    c.face C t h s f g x = c.face C t h s f g y := by
  apply c.enact_eq C t h H
  rw [map_mul, map_mul, Chart.map_pose, Chart.map_pose, show π ∘ x = π ∘ y from funext he]

lemma enact_target (l : c.a.Levels) (p : c.Masks F.W) :
    c.enact C t h l p ∈ c.targets C t h :=
  ⟨l, p.1, c.enact_lat C t h l p⟩

lemma target_enact {x : C.Strings} (hx : x ∈ c.targets C t h) :
    ∃ l p, x = c.enact C t h l p := by
  obtain ⟨l, g, hx⟩ := hx
  obtain ⟨p, hp⟩ := Pose.exists_play l (C.tags c.i) t.z (fun _ => z_tag C t _ _ (h _))
    (x c.i) g hx
  exact ⟨l, p, c.ext hp⟩

lemma face_target (x : s.I → F.W) :
    c.face C t h s f g x ∈ c.targets C t h :=
  c.enact_target ..

lemma target_face (hs : s.Full) {x : C.Strings} (hx : x ∈ c.targets C t h) :
    ∃ y, c.face C t h s f g y = x := by
  let : IsLocalRing F.W := Tags.localRing
  obtain ⟨l, p, rfl⟩ := c.target_enact C t h hx
  obtain ⟨y, hy⟩ := (s.slide_mem_troupe f g (Pose.cast l p)).mp (by rw [hs]; trivial)
  refine ⟨y, c.enact_eq C t h t.leg ?_⟩
  rw [← Pose.map_cast, ← Pose.map_cast, hy]

lemma showplace_sub (d : ℝ) :
    c.showplace C t h s f g d ⊆ c.tube C t h d := by
  rintro x ⟨y, hy⟩
  exact ⟨_, c.face_target C t h s f g y, hy⟩

lemma showplace_full (hs : s.Full) (d : ℝ) :
    c.showplace C t h s f g d = c.tube C t h d := by
  apply Set.Subset.antisymm (c.showplace_sub ..)
  rintro x ⟨z, hz, near⟩
  obtain ⟨y, rfl⟩ := c.target_face C t h s f g hs hz
  exact ⟨y, near⟩

lemma paradigm_of_showplace {d : ℝ} (hd : 0 < d) {x : C.Strings}
    (hx : x ∈ c.showplace C t h s f g d) :
    c.Paradigm C t h x :=
  ⟨d, hd, c.showplace_sub _ _ _ _ _ _ _ hx⟩

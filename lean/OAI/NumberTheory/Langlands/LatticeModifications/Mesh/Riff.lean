module

public import OAI.NumberTheory.Langlands.LatticeModifications.MeshSwitch
public import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
# Tensor calculus for the scanner

An ensemble of beams, with a common probe. We often assemble such
ensembles as an external tensor product up to a single power-compatible
change of labels ("gate"). Since order and associations don't matter
then, using a commutative monoid simplifies things considerably.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mesh
open Lab EN

variable {K : LabelKit}

structure Riff (G : Geo K) (X : Type*) where
  lab : Lab K
  b : State G lab
  beam : X → RayBeam (State G lab)

namespace Riff

variable {G : Geo K} {X Y : Type*}
local notation "T" => Riff G X

def Related (u v : T) : Prop :=
  ∃ g : Gate u.lab v.lab, push g u.b = v.b ∧
    ∀ i t, push g ((u.beam i).point t) = (v.beam i).point t

def tens (u v : T) : T :=
  ⟨_,u.b ⊗ₑ v.b,fun i => (u.beam i).tens (v.beam i)⟩

instance : Zero T := ⟨⟨K.unit,0,fun _ => 0⟩⟩

instance : Setoid T where
  r := Related
  iseqv := {
    refl u := ⟨Gate.refl _,push_refl _, fun _ _ => push_refl _⟩
    symm := by
      rintro _ _ ⟨g,h,p⟩
      exact ⟨g.symm,by rw [← h,push_symm_push],fun _ _ => by rw [← p,push_symm_push]⟩
    trans := by
      rintro _ _ _ ⟨g,h,p⟩ ⟨G,H,P⟩
      exact ⟨g.trans G,by rw [push_trans,h,H],fun _ _ => by rw [push_trans,p,P]⟩
  }

def Song (G : Geo K) (X : Type*) := Quotient (inferInstance : Setoid (Riff G X))

def song (u : T) : Song G X := Quotient.mk' u

lemma song_eq {u v : T} : u.song = v.song ↔ u.Related v := Quotient.eq

lemma song_surjective : Function.Surjective (song (G := G) (X := X)) :=
  Quotient.mk_surjective

instance : Zero (Song G X) := ⟨song 0⟩
instance : Add (Song G X) := ⟨Quotient.lift₂ (fun u v => song (tens u v)) (by
  rintro a b c d ⟨g,p,q⟩ ⟨h,r,s⟩
  rw [song_eq]
  refine ⟨g.prod h,?_,?_⟩ <;> simp [tens,RayBeam.tens,p,q,r,s,push_prod])⟩

lemma song_zero : song (0 : T) = 0 := rfl
lemma song_tens (u v : T) : (u.tens v).song = u.song + v.song := rfl

instance : AddCommMonoid (Song G X) where
  nsmul := nsmulRec
  add_assoc a b c := by
    obtain ⟨u,rfl⟩ := song_surjective a
    obtain ⟨v,rfl⟩ := song_surjective b
    obtain ⟨w,rfl⟩ := song_surjective c
    repeat' rw [←song_tens]
    exact song_eq.mpr ⟨Gate.assoc ..,push_assoc ..,fun _ _ => push_assoc ..⟩
  add_comm a b := by
    obtain ⟨u,rfl⟩ := song_surjective a
    obtain ⟨v,rfl⟩ := song_surjective b
    rw [←song_tens, ←song_tens]
    exact song_eq.mpr ⟨Gate.swap ..,push_swap ..,fun _ _ => push_swap ..⟩
  add_zero a := by
    obtain ⟨u,rfl⟩ := song_surjective a
    rw [←song_zero,←song_tens]
    exact song_eq.mpr ⟨Gate.prodUnit ..,push_prodUnit ..,fun _ _ => push_prodUnit ..⟩
  zero_add a := by
    obtain ⟨u,rfl⟩ := song_surjective a
    rw [←song_zero,←song_tens]
    exact song_eq.mpr ⟨Gate.unitProd ..,push_unitProd ..,fun _ _ => push_unitProd ..⟩

def Song.lift {M : Type*} [AddMonoid M] (f : T → M)
    (h0 : f 0 = 0) (h : ∀ u v, f (tens u v) = f u + f v)
    (q : ∀ u v, u.Related v → f u = f v) : Song G X →+ M where
  toFun := Quotient.lift f q
  map_zero' := h0
  map_add' a b := by
    obtain ⟨u,rfl⟩ := song_surjective a
    obtain ⟨v,rfl⟩ := song_surjective b
    exact h u v

def reindex (u : T) (f : Y → X) : Riff G Y :=
  ⟨_,u.b,fun i => u.beam (f i)⟩

def Song.reindex (f : Y → X) : Song G X →+ Song G Y :=
  lift (fun u => (u.reindex f).song) rfl (fun _ _ => rfl) (by
    rintro _ _ ⟨g,p,q⟩; exact song_eq.mpr ⟨g,p,fun _ => q _⟩)

lemma song_reindex (u : T) (f : Y → X) :
    Song.reindex f u.song = (u.reindex f).song := rfl

def Song.mute : Song G X →+ Song G X :=
  lift (fun u => song ⟨_,0,u.beam⟩) rfl (by
    intro u v
    rw [←song_tens]
    simp [tens]; rfl) (by
      rintro _ _ ⟨g,-,q⟩
      exact song_eq.mpr ⟨g,push_zero _ _,q⟩)

lemma exists_probe {A : Lab K} (y : X → RayBeam (State G A)) (s : Song G X)
    (h : Song.mute s = song ⟨_,0,y⟩) :
    ∃ b, s = song ⟨_,b,y⟩ := by
  obtain ⟨u,rfl⟩ := song_surjective s
  change song ⟨_,0,u.beam⟩ = _ at h
  obtain ⟨g,-,q⟩ := song_eq.mp h
  exact ⟨push g u.b,song_eq.mpr ⟨g,rfl,q⟩⟩

lemma song_congr {A : Lab K} (b : State G A) (y z : X → RayBeam (State G A))
    (h : ∀ i t, (y i).point t = (z i).point t) :
    song ⟨_,b,y⟩ = song ⟨_,b,z⟩ :=
  song_eq.mpr ⟨Gate.refl _,push_refl _,fun i t => (push_refl _).trans (h i t)⟩

def Song.normSq : Song G X →+ ℝ :=
  lift (fun u => dist u.b 0 ^ 2)
    (show dist (0 : State G K.unit) 0 ^ 2 = 0 by simp)
    (fun _ _ => dist_tens_zero_sq ..)
    (by rintro _ _ ⟨g,h,-⟩; rw [← h,dist_push_zero])

lemma normSq_song (u : T) : Song.normSq u.song = dist u.b 0 ^ 2 := rfl

def Song.variance (i : X) : Song G X →+ ℝ :=
  lift (fun u => (u.beam i).variance) rfl (fun _ _ => rfl) (by
    rintro _ _ ⟨g,-,q⟩
    rw [RayBeam.variance_eq,RayBeam.variance_eq,←q,dist_push_zero])

lemma variance_song (u : T) (i : X) :
    Song.variance i u.song = (u.beam i).variance := rfl

def Song.cash (i : X) : Song G X →+ ℝ :=
  lift (fun u => Rates.beta (u.beam i).dir 0 u.b)
    (Rates.beta_self _ (0 : State G K.unit))
    (by
      intro u v
      change Rates.beta ((u.beam i).tens (v.beam i)).dir 0 (u.b ⊗ₑ v.b) = _
      rw [←zero_tens_zero G u.lab v.lab,Rates.beta,RayBeam.dir_busemann_tens,neg_add]
      rfl)
    (by
      rintro u v ⟨g,h,q⟩
      rw [← h,←push_zero G g]
      unfold Rates.beta
      rw [(u.beam i).dir_busemann_map (v.beam i) (push g)
        (isometry_iff_dist_eq.mpr (fun _ _ => dist_push _ _ _))
        (fun _ _ => q _ _)])

lemma cash_song (u : T) (i : X) :
    Song.cash i u.song = Rates.beta (u.beam i).dir 0 u.b := rfl

lemma sum_pi {ι : Type*} [Fintype ι] {L : Lab K}
    {A : ι → Lab K} (p : Parts L A) (b : ∀ j, State G (A j))
    (y : ∀ j, X → RayBeam (State G (A j))) :
    ∑ j, song ⟨_,b j,y j⟩ = song ⟨_,tensPi p b,fun i => RayBeam.pi p (fun j => y j i)⟩ := by
  classical
  have hex := tensPi_induct p
    (fun s _ g => ∃ v, (∀ i t, (v i).point t = g G (fun j => (y j i).point t)) ∧
      ∑ j ∈ s, song ⟨_,b j,y j⟩ = song ⟨_,g G b,v⟩)
    ⟨fun _ => 0,fun _ _ => rfl,by rw [Finset.sum_empty]; rfl⟩
    (by
      rintro j s hj _ g ⟨v,h,e⟩
      refine ⟨fun i => (y j i).tens (v i),?_,?_⟩
      · simp [RayBeam.tens,h]
      · rw [Finset.sum_insert hj,e,←song_tens]; rfl)
    (by
      rintro L' f g ⟨v,h,e⟩
      let w (i : X) : RayBeam (State G L) := {
        point := fun t => push f ((v i).point t)
        variance := (v i).variance
        start := by rw [RayBeam.start,push_zero]
        ray := by intros; rw [dist_push]; apply RayBeam.ray <;> assumption
      }
      refine ⟨w,?_,e.trans (song_eq.mpr ⟨f,rfl,fun _ _ => rfl⟩)⟩
      simp [w,h])
  obtain ⟨v,h,e⟩ := hex
  exact e.trans (song_congr _ _ _ h)

section
variable {R : RateAtlas K} {A : Lab finiteKit}
    (y : X → RayBeam (R.Family G A))

def rate (w : PosReal) : T :=
  ⟨_,0,fun i => (y i).take w⟩

lemma rate_add (a b : PosReal) :
    (rate y (a + b)).song = (rate y a).song + (rate y b).song := by
  rw [←song_tens]
  symm
  refine song_eq.mpr ⟨R.join (a := a) (b := b) rfl A, ?_, ?_⟩
  · change push _ ((0 : State G (R a A)) ⊗ₑ (0 : State G (R b A))) = 0
    erw [zero_tens_zero,push_zero]
  · intro i t
    exact ((y i).point t).coherence rfl

lemma rate_nsmul (a b : PosReal) (n : ℕ) (h : n * (a : ℝ) = b) :
    (rate y b).song = n • (rate y a).song := by
  induction n generalizing b with
  | zero =>
    norm_num at h
    exact False.elim (b.property.ne h)
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num at h
      rw [Subtype.ext h, zero_add, one_smul]
    let w : PosReal := ⟨n * (a:ℝ), mul_pos (by positivity) a.property⟩
    have e : w + a = b := Subtype.ext (by unfold w; simpa [add_mul] using h)
    rw [←e,rate_add,ih w rfl,succ_nsmul]

end
end Riff

end OAI.NumberTheory.Langlands.LatticeModifications.Mesh

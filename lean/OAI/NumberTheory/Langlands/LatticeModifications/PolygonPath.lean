module

public import OAI.NumberTheory.Langlands.LatticeModifications.DownPath.Down
public import OAI.NumberTheory.Langlands.LatticeModifications.StepQuot
public import OAI.NumberTheory.Langlands.FlagPoint.Grades

/-! # Downward paths from L to zL are flags -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Pointwise

variable {R B V : Type} [CommRing R] [CommRing B] [AddCommGroup V] [Module R V]
variable {z : R} {π : R →+* B} {L : Submodule R V}

/-- X is the inverse image of F. -/
structure Tracks (X : Submodule R V) (F : Submodule B (Change π L)) : Prop where
  le : X ≤ L
  mem (x : L) : (x : V) ∈ X ↔ toChange π L x ∈ F

namespace Tracks

variable {X Y : Submodule R V} {F G : Submodule B (Change π L)}

lemma modify {r : ℕ} (q : QuotientPoint B (Change π L) r) :
    Tracks (_root_.OAI.NumberTheory.Langlands.LatticeModifications.modify q) q.kernel :=
  ⟨modify_le q, mem_modify q⟩

lemma mono (h : Tracks X F) (k : Tracks Y G) (l : F ≤ G) : X ≤ Y :=
  fun x hx => (k.mem ⟨x, h.le hx⟩).mpr (l ((h.mem _).mp hx))

lemma uniq (h : Tracks X F) (k : Tracks Y F) : X = Y :=
  le_antisymm (h.mono k le_rfl) (k.mono h le_rfl)

lemma top : Tracks L (⊤ : Submodule B (Change π L)) :=
  ⟨le_rfl, fun x => iff_of_true x.2 trivial⟩

lemma bot (H : Leg z π) :
    Tracks (z • L) (⊥ : Submodule B (Change π L)) where
  le := by rintro _ ⟨x, hx, rfl⟩; exact L.smul_mem _ hx
  mem x := by
    rw [Submodule.mem_bot, H.change_eq_zero]
    exact ⟨fun ⟨y, hy, e⟩ => ⟨⟨y, hy⟩, Subtype.ext e⟩,
      fun ⟨y, e⟩ => ⟨y, y.2, congrArg Subtype.val e⟩⟩

lemma kernel (H : Leg z π) (l : X ≤ L) (s : z • L ≤ X) :
    Tracks X (stepKernel π L X) :=
  ⟨l, fun x => (change_mem_stepKernel_iff H (fun _ hx => s ⟨_, hx, rfl⟩) x).symm⟩

lemma mono_iff (H : Leg z π) (h : Tracks X F) (k : Tracks Y G) :
    F ≤ G ↔ X ≤ Y := by
  refine ⟨h.mono k, fun l x => ?_⟩
  obtain ⟨x, rfl⟩ := H.surj_change x
  rw [← h.mem, ← k.mem]
  exact fun hx => l hx

lemma uniq' (H : Leg z π) (h : Tracks X F) (k : Tracks X G) : F = G :=
  le_antisymm ((mono_iff H h k).mpr le_rfl) ((mono_iff H k h).mpr le_rfl)

def onto (h : Tracks X F) : X →ₛₗ[π] F :=
  ((toChange π L).comp (Submodule.inclusion h.le)).codRestrict _
    (fun x => (h.mem _).mp x.2)

lemma surj (H : Leg z π) (h : Tracks X F) : Function.Surjective h.onto := by
  rintro ⟨x, hx⟩
  obtain ⟨x, rfl⟩ := H.surj_change x
  exact ⟨⟨x, (h.mem x).mpr hx⟩, rfl⟩

/-- Identify step quotient with grade. -/
def equiv (H : Leg z π) (h : Tracks X F) (k : Tracks Y G) :
    StepQuot π X Y ≃ₗ[B] F ⧸ G.comap F.subtype :=
  stepQuotEquiv H (Submodule.mkQ _ |>.comp h.onto)
    ((Submodule.mkQ_surjective _).comp (surj H h))
    (fun x => (Submodule.Quotient.mk_eq_zero _).trans (k.mem ⟨x, h.le x.2⟩).symm)

lemma equiv_apply (H : Leg z π) (h : Tracks X F) (k : Tracks Y G) (x : X) :
    equiv H h k (stepQuot π X Y x) = (G.comap F.subtype).mkQ (h.onto x) := by
  erw [equiv, stepQuotEquiv_apply]
  rfl

lemma step_iff (H : Leg z π) (h : Tracks X F) (k : Tracks Y G)
    (l : G ≤ F) {r : ℕ} :
    IsModification z π r X Y ↔ HasRank B (F ⧸ G.comap F.subtype) r :=
  ⟨fun hm => hm.hasRank.equiv (equiv H h k),
    fun hr =>
      ⟨k.mono h l,
        fun x hx => (bot H).mono k bot_le ⟨x, h.le hx, rfl⟩,
        hr.equiv (equiv H h k).symm⟩⟩

end Tracks

variable {m : ℕ} {r : Fin m → ℕ} (f : FlagPoint B (Change π L) r)

/-- The polygon from the flag. -/
def flagPath (i : Fin (m+1)) : Submodule R V :=
  modify (f.project i)

lemma tracks_flagPath (i : Fin (m+1)) : Tracks (flagPath f i) (f.F i) :=
  .modify (f.project i)

lemma flagPath_zero : flagPath f 0 = L :=
  (tracks_flagPath f 0).uniq (by rw [f.zero]; exact .top)

lemma flagPath_last (H : Leg z π) : flagPath f (Fin.last m) = z • L :=
  (tracks_flagPath f _).uniq (by rw [f.last]; exact .bot H)

lemma downPath_flag (H : Leg z π) : DownPath z π r (flagPath f) :=
  fun i => (Tracks.step_iff H (tracks_flagPath f _) (tracks_flagPath f _) (f.step i)).mpr
    (f.grade i).hasRank

lemma flagPath_injective (H : Leg z π) :
    Function.Injective (flagPath (V := V) (L := L) (π := π) (r := r)) := by
  intro f g h
  refine FlagPoint.ext (funext fun i => Tracks.uniq' H (tracks_flagPath f i) ?_)
  rw [h]
  exact tracks_flagPath g i

variable {X : Fin (m+1) → Submodule R V}

lemma DownPath.exists_flag (H : Leg z π) (h : DownPath z π r X)
    (h₀ : X 0 = L) (hm : X (Fin.last m) = z • L) :
    ∃ f : FlagPoint B (Change π L) r, flagPath f = X := by
  let F i := stepKernel π L (X i)
  have ht i : Tracks (X i) (F i) :=
    .kernel H ((h.anti (Fin.zero_le i)).trans_eq h₀) (hm ▸ h.anti (Fin.le_last i))
  have ha : Antitone F :=
    fun _ _ l => (Tracks.mono_iff H (ht _) (ht _)).mpr (h.anti l)
  have hs := Fin.antitone_iff_succ_le.mp ha
  have hz : F 0 = ⊤ := Tracks.uniq' H (ht _) (by rw [h₀]; exact .top)
  let f : FlagPoint B (Change π L) r := {
    F
    anti := ha
    zero := hz
    last := Tracks.uniq' H (ht _) (by rw [hm]; exact .bot H)
    hasRank := FlagPoint.hasRank_of_grades F hz hs (fun i =>
      (Tracks.step_iff H (ht _) (ht _) (hs i)).mp (h i))
  }
  exact ⟨f, funext fun i => (tracks_flagPath f i).uniq (ht i)⟩

end OAI.NumberTheory.Langlands.LatticeModifications

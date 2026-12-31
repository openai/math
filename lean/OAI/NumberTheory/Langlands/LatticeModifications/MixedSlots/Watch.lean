module

public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Near
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Plate

/-!
# Watching a mixed piece

Per-block watchers, joint basics for reposing between strings.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots

open PressureRoots Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {w : Piece l}

open Wall Scene Campaign

namespace Trial

variable (a : Trial w) (s : w.Face)

abbrev scene (i : a.I) := w.scene s (a.tags i)
abbrev strings {i} (x : a.Pose i) := w.strings s (a.sites x)
abbrev label {i} (x : a.Pose i) := w.label (a.sites x)

abbrev watch (b : w.B) :
    Watcher (a.r b).v ((w.rise b).shape (s b)) where
  view := w.view s b
  scene i := (w.rise b).scene (s b) (a.tags i b)
  sees _ := .refl

lemma trained (t : w.Tuned) (b) :
    Trained (a.r b) (w.badges b) a.U ⊤ (a.watch s b) (w.views s b)
      (C := w.page s b) ⟨1, w.rim s b, w.volt s b⟩ :=
  ⟨a.valid_r b, w.sees s b, t s b, zero_le_one⟩

def Complete (i : a.I) :=
  ∀ (b : w.B) (j : w.Slots b), (((a.r b).v i).quake j).Complete

lemma complete (t : w.Tuned) : ∀ᶠ i in a.U.f, a.Complete i :=
  eventually_all.mpr fun b => (a.trained w.base t b).complete

def Open (n : ℕ) {i : a.I} (x : a.Pose i) :=
  ∀ b, (a.r b).Allows (w.badges b) n i (x b)

lemma Open.mono {a : Trial w} {i n m} {x : a.Pose i}
    (hx : a.Open n x) (h : n ≤ m) : a.Open m x :=
  fun b => (hx b).mono h

variable {i : a.I}

def put (x : a.Pose i) (z : (a.scene s i).Strings) : a.Pose i :=
  fun b => (a.watch s b).put (w.views s b) (x b) (w.restrict s b z)

lemma put_strings (x : a.Pose i) : a.put s x (a.strings s x) = x :=
  funext fun b => (a.watch s b).put_strings (w.views s b) (x b)

lemma strings_put (c : a.Complete i) (x : a.Pose i) (z) :
    a.strings s (a.put s x z) = z :=
  funext fun j => congrFun
    ((a.watch s j.1).strings_put (w.views s j.1) (c j.1) (x j.1) (w.restrict s j.1 z)) j.2

lemma label_put (x : a.Pose i) (z) : a.label (a.put s x z) = a.label x :=
  funext fun j => congrFun
    ((a.watch s j.1).label_put (w.views s j.1) (x j.1) (w.restrict s j.1 z)) j.2

lemma open_put (c : a.Complete i) {n} {x : a.Pose i} (hx : a.Open n x)
    {z} (hz : (a.scene s i).Bounded z n) :
    a.Open n (a.put s x z) :=
  fun b => (a.watch s b).allows_put (w.views s b) (c b) (hx b)
    (z := w.restrict s b z) (fun j => hz ⟨b, j⟩)

def rep (z : (a.scene s i).Strings) : (w.sheet s).Strings :=
  fun j => ((a.watch s j.1).scene i).rep (w.page s j.1) (w.restrict s j.1 z) j.2

lemma rep_strings (x : a.Pose i) : a.rep s (a.strings s x) = w.back s (a.sites x) :=
  rfl

lemma close (d : ℝ) :
    ∀ᶠ i in a.U.f, ∀ z : (a.scene s i).Strings,
      CrossNear (.const d) (a.rep s z) z := by
  filter_upwards [a.near s d] with i hi z
  have h (b) : ((a.watch s b).scene i).TagsNear (w.page s b) d :=
    fun j => hi (w.panel s b j)
  have g b := ((h b).rep_cross (w.restrict s b z)).symm
  exact ⟨fun j => (g j.1).lat j.2, fun j => (g j.1).aux j.2⟩

end Trial

lemma Piece.restrict_cross (w : Piece l) (s : w.Face) {z z'} {d}
    {x : (w.scene s z).Strings} {y : (w.scene s z').Strings}
    (h : CrossNear (.const d) x y) (b) :
    CrossNear (.const d) (w.restrict s b x) (w.restrict s b y) :=
  ⟨fun j => h.lat ⟨b, j⟩, fun j => h.aux ⟨b, j⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots

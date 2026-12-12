module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.CLinks


@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace OAI.NumberTheory.Transcendence.Modularity.LLC

namespace MoveSpec

/-- A choice of moves. -/
structure Family where
  move {m n : Lvl} {g} : Dom m n g → (X n ⟶ X m)

/-- Basic structural laws, supplied even for the fallback action. -/
structure Laws (F : Family) : Prop where
  finite {m n g} (hg : Dom m n g) : IsFinite (F.move hg)
  surjective {m n g} (hg : Dom m n g) : Surjective (F.move hg)
  preimage {m n g} (hg : Dom m n g) : F.move hg ⁻¹ᵁ Y m = Y n
  volume_comp {m n g} (hg : Dom m n g) :
    F.move hg ≫ volume m = volume n ≫ Vol.power hg.le (angle m g)
  one {m n} (e : m ≤ n) : F.move (Dom.one e) = fallback e
  comp {l m n g h} (hg : Dom m n g) (hh : Dom l m h) :
    F.move hg ≫ F.move hh = F.move (hg.mul hh)
  rational (m c) : F.move (Dom.of_central m c) = 𝟙 _
  trivial {m k} (hk : Dom m m k) : k ∈ K m → F.move hk = 𝟙 _

/-- Compatibility with markings in characteristic zero. -/
structure MarkLaw (F : Family) : Prop where
  iff {k : Type} [Field k] (i : k →+* ℂ)
    {m n g} (hg : Scaled m n g)
    {x : (X n).pt k} {α} {y : (X m).pt k} {β} :
    Models x α → Models y β →
    ((F.move hg.dom).pt x = y ↔ ∃ φ, Links α β hg φ)
  unique {k : Type} [Field k] (i : k →+* ℂ)
    {m n g} {hg : Scaled m n g}
    {x : (X n).pt k} {α} {y : (X m).pt k} {β} :
    Models x α → Models y β →
    ∀ {φ ψ}, Links α β hg φ → Links α β hg ψ → φ = ψ

/-- Full guarantees, supplied for the actual action. -/
structure Full (F : Family) : Prop extends MarkLaw F where
  of_mem {m n} (e : m ≤ n) (k : GLAd.K) :
    F.move (Dom.of_mem e k.property) = deck e (GLAd.red m k)
  transitive {k : Type} [Field k] {m n} (e : m ≤ n) {x y : (X n).pt k} :
    (fallback e).pt x = (fallback e).pt y →
    ∃ a : K m, (F.move (Dom.k n (K_le m a.property))).pt x = y

end MoveSpec
open MoveSpec

/-- Assembly node: right adelic maps and connectedness. -/
class Moves : Prop where
  exists_family : ∃ F : Family, Laws F ∧ Full F
  connected (m : Lvl) (e : (Sp (Cyclo m)).pt ℂ) :
    ConnectedSpace (pullback (volume m) e.hom : Scheme)

namespace MoveSpec

private def basic : Family where
  move := fun {m} {_} {g} hg => deck hg.le (diagDeck m (angle m g))

private lemma basic_laws : Laws basic where
  finite _ := inferInstanceAs (IsFinite (deck _ _))
  surjective _ := inferInstanceAs (Surjective (deck _ _))
  preimage _ := deck_preimage ..
  volume_comp _ := by simp [basic,deck_volume]
  one _ := by simp [basic,fallback]
  comp _ _ := by simp [basic,deck_comp,reduce_angle]
  rational _ _ := by simp [basic]
  trivial _ hk := by simp [basic,angle_Kp hk]

private lemma existence : ∃ F : Family, Laws F ∧ (Moves → Full F) := by
  by_cases h : Moves
  · obtain ⟨F,hF,hF'⟩ := Moves.exists_family
    exact ⟨F,hF,fun _ => hF'⟩
  · exact ⟨basic,basic_laws,fun h' => (h h').elim⟩

opaque witness : {F : Family // Laws F ∧ (Moves → Full F)} :=
  ⟨existence.choose,existence.choose_spec⟩

lemma laws : Laws witness.val := witness.property.1

lemma full [Moves] : Full witness.val := witness.property.2 ‹_›

end MoveSpec

variable {l m n : Lvl} {g h : GLAd}

/-- Right translation at suitable levels. -/
def move (hg : Dom m n g) : X n ⟶ X m :=
  witness.val.move hg

instance (hg : Dom m n g) : IsFinite (move hg) := laws.finite hg

instance (hg : Dom m n g) : Surjective (move hg) := laws.surjective hg

lemma move_congr {hg : Dom m n g} {hh : Dom m n h} (e : g = h) :
    move hg = move hh := by subst h; rfl

@[simp] lemma move_preimage (hg : Dom m n g) : move hg ⁻¹ᵁ Y m = Y n :=
  laws.preimage hg

@[reassoc] lemma move_volume (hg : Dom m n g) :
    move hg ≫ volume m = volume n ≫ Vol.power hg.le (angle m g) :=
  laws.volume_comp hg

@[reassoc] lemma move_comp (hg : Dom m n g) (hh : Dom l m h) :
    move hg ≫ move hh = move (hg.mul hh) :=
  laws.comp hg hh

lemma move_one (e : m ≤ n) : move (Dom.one e) = fallback e :=
  laws.one e

lemma move_one' (e : Dom m n 1) : move e = fallback e.le :=
  move_one e.le

@[simp] lemma move_id (m : Lvl) : move (Dom.one (le_refl m)) = 𝟙 _ := by
  rw [move_one le_rfl,fallback_self]

@[simp] lemma move_central (m c) : move (Dom.of_central m c) = 𝟙 _ :=
  laws.rational m c

lemma move_trivial (hg : Dom m m g) (hk : g ∈ K m) : move hg = 𝟙 _ :=
  laws.trivial hg hk

lemma move_trivial' (hg : Dom m n g) (hk : g ∈ K m) :
    move hg = move (Dom.one hg.le) := by
  have h := Dom.k m (K_le m hk)
  simpa [move_trivial h hk] using (move_comp (Dom.one hg.le) h).symm

lemma move_eq (hg : Dom m n g) (hh : Dom m n h) (hk : g⁻¹ * h ∈ K m) :
    move hg = move hh := by
  have he := Dom.k m (K_le m hk)
  rw [← Category.comp_id (move hg), ← move_trivial he hk, move_comp]
  exact move_congr (mul_inv_cancel_left ..)

lemma move_quot (hg : Dom m n g) (hh : Dom m n h)
    (e : (g : GLAd ⧸ K m) = (h : GLAd ⧸ K m)) :
    move hg = move hh :=
  move_eq hg hh (QuotientGroup.eq.mp e)

lemma move_central_mul (hg : Dom m n g) (c) :
    move ((Dom.of_central n c).mul hg) = move hg := by
  rw [← move_comp (Dom.of_central n c) hg, move_central, Category.id_comp]

@[reassoc] lemma move_comp_eq (hg : Dom m n g) (hh : Dom l m h)
    {u} (hu : Dom l n u) (e : g * h = u) :
    move hg ≫ move hh = move hu :=
  (move_comp hg hh).trans (move_congr e)

@[reassoc] lemma move_comp_one (hg : Dom m n g) (e : l ≤ m) :
    move hg ≫ move (Dom.one e) = move (hg.mono_left e) :=
  move_comp_eq _ _ _ (mul_one g)

@[reassoc] lemma move_one_comp (e : m ≤ n) (hh : Dom l m h) :
    move (Dom.one e) ≫ move hh = move (hh.mono_right e) :=
  move_comp_eq _ _ _ (one_mul h)

instance (hg : Dom m m g) : IsIso (move hg) :=
  ⟨⟨move hg.inv,
    (move_comp_eq _ _ (Dom.one le_rfl) (mul_inv_cancel _)).trans (move_id m),
    (move_comp_eq _ _ (Dom.one le_rfl) (inv_mul_cancel _)).trans (move_id m)⟩⟩

section

variable {R : Type} [CommRing R]

lemma vol_move (hg : Dom m n g) (x : (X n).pt R) :
    vol ((move hg).pt x) = angle m g • (vol x).reduce hg.le := by
  rw [vol, ← Scheme.pt.pt_comp, move_volume, Scheme.pt.pt_comp, Vol.ofPt_power]
  rfl

lemma move_pt_comp (hg : Dom m n g) (hh : Dom l m h) (x : (X n).pt R) :
    (move hh).pt ((move hg).pt x) = (move (hg.mul hh)).pt x := by
  rw [← Scheme.pt.pt_comp, move_comp]

@[simp] lemma move_interior [IsLocalRing R] (hg : Dom m n g) (x : (X n).pt R) :
    ((move hg).pt x).support ∈ Y m ↔ x.support ∈ Y n := by
  rw [← move_preimage hg]; rfl

lemma Models.exists_move [IsLocalRing R] (hg : Dom m n g) (hm : m.Good R)
    {x : (X n).pt R} {α} (hx : Models x α) :
    ∃ β, Models ((move hg).pt x) β :=
  Models.exists_of_interior hm ((move_interior hg x).mpr hx.interior)

end

open Filter Topology

/-- Local constancy (including domain condition). -/
lemma eventually_move (hg : Dom m n g) :
    ∀ᶠ h in 𝓝 g, ∃ hh : Dom m n h, move hg = move hh := by
  have h : ∀ᶠ h in 𝓝 g, g⁻¹ * h ∈ K m :=
    (continuous_const.mul continuous_id').continuousAt (by simpa using (K_co m).nhds)
  filter_upwards [h] with k hk
  have hd : Dom m n k := by simpa using hg.mul (Dom.k m (K_le m hk))
  exact ⟨hd,move_eq hg hd hk⟩

variable [Moves]

lemma connected_complex (m : Lvl) (e : (Sp (Cyclo m)).pt ℂ) :
    ConnectedSpace (pullback (volume m) e.hom : Scheme) :=
  Moves.connected m e

lemma move_K (e : m ≤ n) (k : GLAd.K) :
    move (Dom.of_mem e k.property) = deck e (GLAd.red m k) :=
  full.of_mem e k

lemma Models.move_K {R : Type} [CommRing R] {x : (X n).pt R} {α}
    (hx : Models x α) (e : m ≤ n) (k : GLAd.K) (hm : m.Good R) :
    Models ((move (Dom.of_mem e k.property)).pt x) ((α.restrict e).change (GLAd.red m k)) := by
  rw [LLC.move_K]; exact hx.deck e _ hm

lemma exists_move_K (e : m ≤ n) (a : GLMark m) :
    ∃ k : GLAd.K, move (Dom.of_mem e k.property) = deck e a := by
  obtain ⟨k,rfl⟩ := GLAd.surjective_red m a
  exact ⟨k, move_K e k⟩

variable {k : Type} [Field k]

lemma move_transitive (e : m ≤ n) {x y : (X n).pt k}
    (eq : (move (Dom.one e)).pt x = (move (Dom.one e)).pt y) :
    ∃ a : K m, (move (Dom.k n (K_le m a.property))).pt x = y := by
  rw [move_one e] at eq
  exact full.transitive e eq

lemma move_eq_iff (e : m ≤ n) (x y : (X n).pt k) :
    (move (Dom.one e)).pt x = (move (Dom.one e)).pt y ↔
    ∃ a : K m, (move (Dom.k n (K_le m a.property))).pt x = y := by
  refine ⟨move_transitive e,?_⟩
  rintro ⟨a,rfl⟩
  rw [move_pt_comp, move_trivial' _ (mul_mem a.property (one_mem _))]

variable {x : (X n).pt k} {α : Mark n k} {y : (X m).pt k} {β : Mark m k}

namespace Models

lemma move_iff (i : k →+* ℂ) (hg : Scaled m n g)
    (hx : Models x α) (hy : Models y β) :
    (move hg.dom).pt x = y ↔ ∃ φ, Links α β hg φ :=
  MoveSpec.full.iff i hg hx hy

lemma links_unique (i : k →+* ℂ) {hg : Scaled m n g}
    (hx : Models x α) (hy : Models y β)
    {φ ψ} (hφ : Links α β hg φ) (hψ : Links α β hg ψ) :
    φ = ψ :=
  MoveSpec.full.unique i hx hy hφ hψ

lemma existsUnique_links (i : k →+* ℂ) (hg : Scaled m n g)
    (hx : Models x α) (hy : Models ((move hg.dom).pt x) β) :
    ∃! φ, Links α β hg φ := by
  obtain ⟨φ,hφ⟩ := (hx.move_iff i hg hy).mp rfl
  exact ⟨φ,hφ,fun _ hψ => hx.links_unique i hy hψ hφ⟩

end Models

/-- Identification of moves, already determined by the marking property
for scaled arrows together with the basic laws. -/
lemma move_unique [IsAlgClosed k] (i : k →+* ℂ) {a : k} (ha : Transcendental ℤ a)
    {F : Family} (hF : Laws F) (hM : MarkLaw F) (hg : Dom m n g) :
    F.move hg = move hg := by
  obtain ⟨c,_,hs,_⟩ := hg.exists_scaled
  let hc := Dom.of_central n c
  suffices F.move (hc.mul hg) = move (hc.mul hg) by
    rwa [move_central_mul hg, ← hF.comp hc hg,hF.rational,Category.id_comp] at this
  apply ext_models ha
  intro x α hx _
  have : CharZero k := ⟨fun _ _ e => by simpa using congrArg i e⟩
  obtain ⟨β,hβ⟩ := hx.exists_move hs.dom (m.good_rat k)
  exact (hM.iff i hs hx hβ).mpr ((hx.move_iff i hs hβ).mp rfl)

end OAI.NumberTheory.Transcendence.Modularity.LLC

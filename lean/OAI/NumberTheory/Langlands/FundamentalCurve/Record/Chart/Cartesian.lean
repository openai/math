module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Record.Chart.Model
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Cartesian
import Mathlib.CategoryTheory.Types.Basic

/-!
# Base change for chart presentations

The presentation before stackification is a category fibered in groupoids over the
affines. To prove it, we transport any zigzag through a base change, extracting a
vertical arrow to the pulled-back target.
-/

noncomputable section

open CategoryTheory OAI.NumberTheory.Langlands.FundamentalCurve.Sites

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Record.Chart

variable {k : Type} [CommRing k] {κ : Cardinal.{0}} {X : Chart κ (Aff k)} {S : Aff k}

@[expose] public section

/-- Base change test. -/
def pull (b : X.model.Test) (p : S ⟶ b.base) : X.model.Test :=
  test (p ≫ pt b)

/-- Base change arrow. -/
def pullArr (b : X.model.Test) (p : S ⟶ b.base) : pull b p ⟶ b :=
  gen p (Placement.refl _) (by rw [X.act_refl, Category.comp_id]; rfl)

@[simp] theorem base_pullArr (b : X.model.Test) (p : S ⟶ b.base) :
    baseMap (pullArr b p) = p := base_gen _ _ _

@[simp] theorem pullArr_id (b : X.model.Test) :
    pullArr b (𝟙 _) = (𝟙 b : pull b (𝟙 _) ⟶ b) :=
  gen_id b _

end

namespace BaseChange

variable {a b c : X.model.Test}

/-- "Transport state" for pushing zigzags forward. -/
private structure State (a b : X.model.Test) where
  p : a.base ⟶ b.base
  w : a ⟶ pull b p

private def vert (p : S ⟶ b.base) (q : b.base ⟶ c.base) (m) (h : pt b ≫ X.act m = q ≫ pt c) :
    pull b p ⟶ pull c (p ≫ q) :=
  vgen m (by simp [h])

private def move (q : b.base ⟶ c.base) (m) (h : pt b ≫ X.act m = q ≫ pt c)
    (s : State a b) : State a c :=
  ⟨s.p ≫ q, s.w ≫ vert _ _ _ h⟩

private theorem move_id (s : State a b) (h) :
    move (c := b) (𝟙 _) (Placement.refl _) h s = s := by
  change State.mk s.p (s.w ≫ _) = s
  have hz : vert s.p (𝟙 _) (Placement.refl _) h = 𝟙 _ := gen_id _ _
  rw [hz]
  exact congrArg (State.mk s.p) (Category.comp_id _)

private theorem move_comp {d : X.model.Test} (s : State a b)
    (q : b.base ⟶ c.base) (m) (h) (r : c.base ⟶ d.base) (n) (i) (hk) :
    move (c := d) (q ≫ r) (m.thenPlace n) hk s = move r n i (move (c := c) q m h s) := by
  have hcmp : vert s.p q m h ≫ vert (s.p ≫ q) r n i =
      vert s.p (q ≫ r) (m.thenPlace n) hk := gen_comp _ _ _ _ _ _
  refine congrArg (State.mk (s.p ≫ q ≫ r)) ?_
  rw [← hcmp]
  exact (Category.assoc _ _ _).symm

private abbrev testOf (b : X.raw.Test) : X.model.Test := ⟨_, b.data⟩

private def rawState (a : X.model.Test) : X.raw.Test ⥤ Type 1 where
  obj b := State a (testOf b)
  map f := ↾(move f.base f.move f.square)
  map_id _ := by
    ext s
    exact move_id s _
  map_comp {_ c d} f g := by
    ext s
    exact move_comp (c := testOf c) (d := testOf d) s
      f.base f.move f.square g.base g.move g.square (f ≫ g).square


private theorem rawVerticalIso (a : X.model.Test) {S} {b c : S ⟶ X.obj} (m)
    (h : b ≫ X.act m = c) :
    IsIso (↾(move (a := a) (b := test b) (c := test c) (𝟙 S) m h)) := by
  let i (p : a.base ⟶ S) : pull (test b) p ≅ pull (test c) p := by
    exact (show test (p ≫ b) ≅ test (p ≫ c) from asIso (vgen m (by simp [h])))
  refine ⟨↾fun s => ⟨s.p, s.w ≫ (i s.p).inv⟩, ?_, ?_⟩
  · ext s
    change State.mk s.p ((s.w ≫ (i s.p).hom) ≫ (i s.p).inv) = s
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · ext s
    change State.mk s.p ((s.w ≫ (i s.p).inv) ≫ (i s.p).hom) = s
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

private def state (a : X.model.Test) : X.model.Test ⥤ Type 1 :=
  descend (rawState a) (by
    intro b c f hf
    cases hf with
    | mk m h => exact rawVerticalIso a m h)

private def transport (f : b ⟶ c) (s : State a b) : State a c :=
  (state a).map f s

private theorem transport_id (s : State a b) : transport (𝟙 b) s = s :=
  ConcreteCategory.congr_hom ((state a).map_id b) s

private theorem transport_comp {d} (f : b ⟶ c) (g : c ⟶ d) (s : State a b) :
    transport (f ≫ g) s = transport g (transport f s) :=
  ConcreteCategory.congr_hom ((state a).map_comp f g) s

private theorem transport_gen (p : b.base ⟶ c.base) (m) (h) (s : State a b) :
    transport (gen p m h : b ⟶ c) s = move p m h s :=
  ConcreteCategory.congr_hom (descend_gen (rawState a) _ p m h) s

private def read (s : State a b) : a ⟶ b := s.w ≫ pullArr _ _

private def Sound (f : b ⟶ c) : Prop :=
  ∀ (a) (s : State a b), read (transport f s) = read s ≫ f ∧
    baseMap (transport f s).w = baseMap s.w

private theorem sound_gen (q : b.base ⟶ c.base) (m) (h) : Sound (gen q m h : b ⟶ c) := by
  intro a s
  rw [transport_gen]
  refine ⟨?_, ?_⟩
  · change (s.w ≫ vert s.p q m h) ≫ pullArr c _ = (s.w ≫ pullArr b _) ≫ _
    rw [Category.assoc, Category.assoc]
    congr 1
    unfold pullArr vert vgen
    erw [gen_comp, gen_comp]
    rfl
  · change baseMap (s.w ≫ vert s.p q m h) = _
    rw [baseMap_comp]
    have : baseMap (vert s.p q m h) = 𝟙 a.base := base_gen _ _ _
    rw [this]
    rfl

private theorem sound_inv (f : b ⟶ c) [IsIso f] (hf : Sound f) : Sound (inv f) := by
  intro a s
  have := hf a (transport (inv f) s)
  rw [← transport_comp, IsIso.inv_hom_id, transport_id] at this
  exact ⟨by rw [this.1, Category.assoc, IsIso.hom_inv_id, Category.comp_id], this.2.symm⟩

private theorem sound (f : b ⟶ c) : Sound f := by
  refine hom_induction (fun _ _ => Sound) (fun _ _ => sound_gen)
    (fun _ _ _ _ _ => sound_inv _ (sound_gen _ _ _)) ?_ b c f
  intro b c d f g hf hg a s
  rw [transport_comp]
  obtain ⟨hgf, hbase⟩ := hg a (transport f s)
  obtain ⟨hf₁, hf₂⟩ := hf a s
  exact ⟨by rw [hgf, hf₁, Category.assoc], hbase.trans hf₂⟩

private def start (a : X.model.Test) : State a a := ⟨𝟙 _, 𝟙 _⟩

private def extract (f : a ⟶ b) : State a b := transport f (start a)

private theorem read_extract (f : a ⟶ b) : read (extract f) = f := by
  rw [extract, (sound f a _).1]
  have h : read (start a) = 𝟙 a := by
    change 𝟙 a ≫ (pullArr a (𝟙 _) : a ⟶ a) = 𝟙 a
    exact (Category.id_comp _).trans (pullArr_id a)
  rw [h, Category.id_comp]

private theorem extract_vertical (f : a ⟶ b) :
    baseMap (extract f).w = 𝟙 a.base :=
  (sound f a _).2.trans (baseMap_id a)

private theorem extract_base (f : a ⟶ b) :
    (extract f).p = baseMap f := by
  conv_rhs => rw [← read_extract f, read, baseMap_comp, base_pullArr, extract_vertical]
  rfl

private theorem extract_form (f : a ⟶ b) (p : a.base ⟶ b.base) (hp : baseMap f = p) :
    ∃ v : a ⟶ pull b p, baseMap v = 𝟙 a.base ∧ v ≫ pullArr b p = f ∧
      extract f = ⟨p, v⟩ := by
  replace hp := (extract_base f).trans hp
  subst p
  exact ⟨_, extract_vertical f, read_extract f, rfl⟩

private theorem transport_pull (c : X.model.Test) (p : S ⟶ c.base)
    (s : State a (pull c p)) : transport (pullArr c p) s = ⟨s.p ≫ p, s.w⟩ := by
  erw [pullArr, transport_gen]
  refine congrArg (State.mk (s.p ≫ p)) ?_
  have h : ∀ e, vert (b := pull c p) (c := c) s.p p (Placement.refl _) e = 𝟙 _ :=
    fun _ => gen_id _ _
  rw [h]
  exact Category.comp_id _

private theorem pullArr_inj (p : S ⟶ b.base) (f g : a ⟶ pull b p)
    (he : f ≫ pullArr b p = g ≫ pullArr b p) (hp : baseMap f = baseMap g) : f = g := by
  have h := congrArg (fun k => transport k (start a)) he
  rw [transport_comp, transport_comp] at h
  change transport _ (extract f) = transport _ (extract g) at h
  rcases extract_form f _ hp with ⟨v, _, ev, hv⟩
  rcases extract_form g _ rfl with ⟨w, _, ew, hw⟩
  rw [hv, hw, transport_pull, transport_pull] at h
  have : v = w := eq_of_heq (State.mk.inj h).2
  exact ev.symm.trans (this ▸ ew)

end BaseChange

public theorem pullArr_comp {T} (b : X.model.Test) (q : T ⟶ b.base) (p : S ⟶ T) :
    pullArr (pull b q) p ≫ pullArr b q = pullArr b (p ≫ q) :=
  gen_comp _ _ _ _ _ _

private theorem cart_pull (b : X.model.Test) (q : S ⟶ b.base) :
    Cartesian (pullArr b q) := by
  intro a f p hp
  rw [base_pullArr] at hp
  obtain ⟨v, hv, he, -⟩ := BaseChange.extract_form f _ hp
  let v' : a ⟶ pull (pull b q) p := v
  let g := v' ≫ pullArr (pull b q) p
  have h : g ≫ pullArr b q = f := by
    dsimp only [g]
    erw [Category.assoc, pullArr_comp]
    exact he
  have hb : baseMap g = p := by
    dsimp only [g]
    rw [baseMap_comp, base_pullArr]
    have hv' : baseMap v' = 𝟙 a.base := hv
    rw [hv']
    rfl
  exact ⟨g, ⟨h, hb⟩, fun k hk =>
    BaseChange.pullArr_inj q k g (hk.1.trans h.symm) (hk.2.trans hb.symm)⟩

variable {a b : X.model.Test}

/-- A generator factors as a vertical move followed by a base change. -/
public theorem gen_factor (p : a.base ⟶ b.base) (m) (h : pt a ≫ X.act m = p ≫ pt b) :
    (gen p m h : a ⟶ b) = vgen m h ≫ pullArr b p :=
  by unfold vgen pullArr; erw [gen_comp]; rfl

public instance : IsPrest X.model where
  cartesian := by
    intro a b f
    refine hom_induction (fun _ _ g => Cartesian g) ?_
      (fun _ _ _ _ _ => Cartesian.of_iso _)
      (fun _ _ _ _ _ h h' => h.comp h') _ _ f
    intro a b p m h
    rw [gen_factor]
    exact (Cartesian.of_iso (vgen m h)).comp (cart_pull _ _)
  hasLift b _ p := ⟨_, pullArr b p, cart_pull _ _, base_pullArr _ _⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Record.Chart

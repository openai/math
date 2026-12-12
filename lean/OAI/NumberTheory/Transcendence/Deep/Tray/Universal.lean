module

public import OAI.NumberTheory.Transcendence.Deep.Tray.Closed
import OAI.NumberTheory.Transcendence.Deep.Tray.Product
import OAI.NumberTheory.Transcendence.Deep.Tray.Sub

/-!
# Existence of the universal tray

See also Tray.U for its functoriality, residue, evaluation.

Given a tray B, a pre-log ring P under its residue ring, and a
filtration length, we form the universal tray receiving:

* a map from B and
* a compatible residue map from P, together with
* lifts of all ring elements and log elements of P (as sets).

The tray exists by universal algebra: take suitable products and pass
to the generated sub-tray.

* `Tray.U B L f`, where `f : B.res.Hom P`
* `Tray.U.base L f` from B, `residue L f` from P
* `x L f`, `m L f` lifts of the elements of the ring and monoid
* `lift`: map out of U given `Tray.UData f T` (base, residue, lifts)
  at a target tray T.
* `Tray.U.ext`: maps to another tray agree if they agree on base
  and lifts.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tray

universe u v w z
open Function

@[expose] public section

/-- Compatible maps into a tray and its residue log ring. -/
@[ext]
structure UBase {B : Tray} {P : PLRing} (f : B.res.Hom P) (T : Tray) where
  base : B.Hom T
  residue : P.Hom T.res
  comm : residue.comp f = base.res

/-- Data represented by U. -/
structure UData {B : Tray} {P : PLRing} (f : B.res.Hom P) (T : Tray)
    extends UBase f T where
  x : P.A → T.deg0
  m : P.M → T.log.M
  red_x (a) : T.red0 (x a) = residue.ring a
  red_m (n) : T.redM (m n) = residue.map n

variable {B T S V : Tray} {P : PLRing} {f : B.res.Hom P}

namespace UBase

def map (d : UBase f T) (φ : T.Hom S) : UBase f S where
  base := φ.comp d.base
  residue := φ.res.comp d.residue
  comm := by rw [PLRing.Hom.comp_assoc, d.comm, Hom.comp_res]

@[simp] lemma map_base (d : UBase f T) (φ : T.Hom S) :
    (d.map φ).base = φ.comp d.base := rfl

@[simp] lemma map_residue (d : UBase f T) (φ : T.Hom S) :
    (d.map φ).residue = φ.res.comp d.residue := rfl

@[simp] lemma map_id (d : UBase f T) : d.map (.id T) = d := by
  apply UBase.ext <;> simp

lemma map_comp (d : UBase f T) (ψ : S.Hom V) (φ : T.Hom S) :
    d.map (ψ.comp φ) = (d.map φ).map ψ := by
  refine UBase.ext rfl ?_
  rw [map_residue, Hom.comp_res]
  rfl

lemma exists_data (d : UBase f T) :
    ∃ e : UData f T, e.toUBase = d := by
  choose x hx using fun a => T.red_ring_surjective (d.residue.ring a)
  choose m hm using fun n => T.red_map_surjective (d.residue.map n)
  exact ⟨⟨d, x, m, hx, hm⟩, rfl⟩

end UBase

namespace UData

attribute [simp] red_x red_m

lemma residue_ext {d e : UData f T}
    (hx : ∀ a, d.x a = e.x a) (hm : ∀ n, d.m n = e.m n) :
    d.residue = e.residue :=
  PLRing.Hom.ext
    (RingHom.ext fun _ => by rw [← red_x, hx, red_x])
    (MonoidHom.ext fun _ => by rw [← red_m, hm, red_m])

@[ext] lemma ext {d e : UData f T} (hb : d.base = e.base)
    (hx : ∀ a, d.x a = e.x a) (hm : ∀ n, d.m n = e.m n) :
    d = e := by
  have h : d.toUBase = e.toUBase := UBase.ext hb (residue_ext hx hm)
  cases d; cases e; cases h; cases funext hx; cases funext hm; rfl

lemma congr_x {d e : UData f T} (h : d = e) (a) : d.x a = e.x a := h ▸ rfl
lemma congr_m {d e : UData f T} (h : d = e) (n) : d.m n = e.m n := h ▸ rfl
lemma congr_base {d e : UData f T} (h : d = e) : d.base = e.base := h ▸ rfl
lemma congr_residue {d e : UData f T} (h : d = e) : d.residue = e.residue := h ▸ rfl

def map (d : UData f T) (φ : T.Hom S) : UData f S where
  toUBase := d.toUBase.map φ
  x a := φ.f0 (d.x a)
  m n := φ.map (d.m n)
  red_x _ := by rw [← φ.res_red_ring, red_x]; rfl
  red_m _ := by rw [← φ.res_red_map, red_m]; rfl

@[simp] lemma map_toUBase (d : UData f T) (φ : T.Hom S) :
    (d.map φ).toUBase = d.toUBase.map φ := rfl

@[simp] lemma map_x (d : UData f T) (φ : T.Hom S) (a) :
    (d.map φ).x a = φ.f0 (d.x a) := rfl

@[simp] lemma map_m (d : UData f T) (φ : T.Hom S) (n) :
    (d.map φ).m n = φ.map (d.m n) := rfl

@[simp] lemma map_id (d : UData f T) : d.map (.id T) = d :=
  ext rfl (fun _ => rfl) (fun _ => rfl)

lemma map_comp (d : UData f T) (ψ : S.Hom V) (φ : T.Hom S) :
    d.map (ψ.comp φ) = (d.map φ).map ψ :=
  ext rfl (fun _ => rfl) (fun _ => rfl)

def gensR (d : UData f T) : Set T :=
  Set.range d.base.f ∪ Set.range fun a => (d.x a : T)

def gensM (d : UData f T) : Set T.log.M :=
  Set.range d.base.map ∪ Set.range d.m

def Generates (d : UData f T) : Prop := T.Generates d.gensR d.gensM

lemma Generates.ext {d : UData f T} (h : d.Generates)
    {φ ψ : T.Hom S} (e : d.map φ = d.map ψ) : φ = ψ := by
  apply Tray.Generates.ext h
  · rintro _ (⟨x, rfl⟩ | ⟨a, rfl⟩)
    · exact Hom.congr_f (congr_base e) x
    · exact congrArg GA.Piece.val (congr_x e a)
  · rintro _ (⟨m, rfl⟩ | ⟨n, rfl⟩)
    · exact Hom.congr_map (congr_base e) m
    · exact congr_m e n

lemma gensR_map (d : UData f T) (φ : T.Hom S) :
    (d.map φ).gensR = φ.f '' d.gensR := by
  rw [gensR, gensR, Set.image_union, ← Set.range_comp, ← Set.range_comp]
  rfl

lemma gensM_map (d : UData f T) (φ : T.Hom S) :
    (d.map φ).gensM = φ.map '' d.gensM := by
  rw [gensM, gensM, Set.image_union, ← Set.range_comp, ← Set.range_comp]
  rfl

end UData
end

/-! ## Existence -/

namespace UData
section
variable {B T : Tray} {P : PLRing} {f : B.res.Hom P}

/-- Pass to sub-trays containing the generators. Residual *log*
injectivity is crucial here. -/
lemma restrict {S : Tray} (d : UData f T)
    {φ : S.Hom T} (h : φ.Strong)
    (hr : d.gensR ⊆ Set.range φ.f) (hm : d.gensM ⊆ Set.range φ.map) :
    ∃ e : UData f S, e.map φ = d := by
  obtain ⟨b, hb⟩ := h.exists_lift d.base
    (fun x => hr (Or.inl ⟨x, rfl⟩)) (fun m => hm (Or.inl ⟨m, rfl⟩))
  choose x hx using fun a =>
    h.range_deg0 (y := d.x a) (hr (Or.inr ⟨a, rfl⟩))
  choose m km using fun n => show d.m n ∈ Set.range φ.map from hm (Or.inr ⟨n, rfl⟩)
  let r : P.Hom S.res := PLRing.Hom.liftInj h.res_ring h.res_map d.residue
    (fun a => S.red0 (x a)) (fun n => S.redM (m n))
    (fun a => by rw [φ.res_red_ring, hx, d.red_x])
    (fun n => by rw [φ.res_red_map, km, d.red_m])
  have kr : φ.res.comp r = d.residue := PLRing.Hom.comp_liftInj ..
  have hc : r.comp f = b.res :=
    PLRing.Hom.cancel_left h.res_ring h.res_map (by
      rw [← PLRing.Hom.comp_assoc, kr, d.comm, ← Hom.comp_res, hb])
  exact ⟨⟨⟨b, r, hc⟩, x, m, fun _ => rfl, fun _ => rfl⟩, ext hb hx km⟩

variable {ι : Type*} {A : ι → Tray}

def familyData (d : ∀ i, UData f (A i)) : UData f (family A) where
  base := toFamily fun i => (d i).base
  residue := toFamilyRes fun i => (d i).residue
  comm := family_res_ext fun i => by
    rw [← PLRing.Hom.comp_assoc, familyEval_toFamilyRes, ← Hom.comp_res,
      familyEval_toFamily, (d i).comm]
  x a := familyDeg0 A fun i => (d i).x a
  m n i := (d i).m n
  red_x a := family_res_ring_ext _ fun i => by
    rw [Hom.res_red_ring, familyEval_f0, (d i).red_x, toFamilyRes_ring, familyResRing_apply]
  red_m n := family_res_map_ext _ fun i => by
    rw [Hom.res_red_map, toFamilyRes_map, familyResMap_apply]
    exact (d i).red_m n

lemma familyData_eval (d : ∀ i, UData f (A i)) (i) :
    (familyData d).map (familyEval A i) = d i :=
  ext rfl (fun _ => rfl) (fun _ => rfl)

end

variable {B : Tray.{u}} {P : PLRing.{v,w}} {f : B.res.Hom P}
    {T : Tray.{z}} {L : ℕ∞}

/-- Pass to the small generated sub-tray. -/
lemma shrink (d : UData f T) (ha : T.At L) :
    ∃ (S : Tray.{max u v w}) (e : UData f S) (φ : S.Hom T),
      S.At L ∧ e.Generates ∧ e.map φ = d := by
  have sh : T.Shadows d.gensR :=
    (Shadows.range d.base).union (Shadows.range_deg0 d.x)
  have : Small.{max u v w} d.gensR := by unfold gensR; infer_instance
  have : Small.{max u v w} d.gensM := by unfold gensM; infer_instance
  obtain ⟨S, φ, h, hr, hm⟩ := subtray_hull.{max u v w} _ d.gensM sh
  obtain ⟨e, he⟩ := d.restrict h
    (by rw [hr]; apply subset_hullR)
    (by rw [hm]; apply subset_hullM)
  exact ⟨S, e, φ, h.atLevel ha,
    h.generates (p := d.gensR) (q := d.gensM)
      (by rw [← gensR_map, he]) (by rw [← gensM_map, he])
      (fun x => by rw [← hr]; exact ⟨x, rfl⟩)
      (fun m => by rw [← hm]; exact ⟨m, rfl⟩), he⟩

structure Test (L : ℕ∞) (f : B.res.Hom P) where
  tray : Tray.{max u v w}
  data : UData f tray
  level : tray.At L

structure Initial (L : ℕ∞) (f : B.res.Hom P) extends Test L f where
  gen : data.Generates
  init : ∀ i : Test L f, ∃ φ, data.map φ = i.data

lemma exists_initial (L : ℕ∞) (f : B.res.Hom P) : Nonempty (Initial L f) := by
  let d := familyData (fun i : Test L f => i.data)
  obtain ⟨S, e, φ, ha, hg, he⟩ := d.shrink (family_at _ fun i => i.level)
  exact ⟨⟨⟨S, e, ha⟩, hg, fun i =>
    ⟨(familyEval _ i).comp φ, by rw [map_comp, he]; exact familyData_eval _ _⟩⟩⟩

def initial (L : ℕ∞) (f : B.res.Hom P) :=
  Classical.choice (exists_initial L f)

lemma Initial.lifts (i : Initial L f) (d : UData f T) (ha : T.At L) :
    ∃ φ, i.data.map φ = d := by
  obtain ⟨S, e, ψ, k, -, he⟩ := d.shrink ha
  obtain ⟨φ, hφ⟩ := i.init ⟨S, e, k⟩
  exact ⟨ψ.comp φ, by rw [map_comp, hφ]; exact he⟩

end UData

/-! ## Universal tray -/

public section

/-- The universal PD tray for `f`, with filtration length `L`.
It represents `UData`: maps from B to a target tray, compatible maps
from P to the residue log ring of the target tray, and lifts to
degree zero (and to logs) of all elements of P's ring (and monoid). -/
def U (B : Tray.{u}) (L : ℕ∞) {P : PLRing.{v,w}} (f : B.res.Hom P) :
    Tray.{max u v w} :=
  (UData.initial L f).tray

namespace U

variable {B : Tray} (L : ℕ∞) {P : PLRing} (f : B.res.Hom P)

lemma level : (B.U L f).At L := (UData.initial L f).level

def base : B.Hom (B.U L f) := (UData.initial L f).data.base

def residue : P.Hom (B.U L f).res := (UData.initial L f).data.residue

def x : P.A → (B.U L f).deg0 := (UData.initial L f).data.x

def m : P.M → (B.U L f).log.M := (UData.initial L f).data.m

lemma comm : (residue L f).comp f = (base L f).res :=
  (UData.initial L f).data.comm

@[simp] lemma red_x (a) :
    (B.U L f).red0 (x L f a) = (residue L f).ring a :=
  (UData.initial L f).data.red_x a

@[simp] lemma red_m (n) :
    (B.U L f).redM (m L f n) = (residue L f).map n :=
  (UData.initial L f).data.red_m n

@[expose, implicit_reducible]
def under : UBase f (B.U L f) :=
  ⟨base L f, residue L f, comm L f⟩

@[expose, implicit_reducible]
def data : UData f (B.U L f) :=
  ⟨under L f, x L f, m L f, red_x L f, red_m L f⟩

@[simp] lemma under_base : (under L f).base = base L f := rfl

@[simp] lemma under_residue : (under L f).residue = residue L f := rfl

@[simp] lemma data_toUBase : (data L f).toUBase = under L f := rfl

@[simp] lemma data_x : (data L f).x = x L f := rfl

@[simp] lemma data_m : (data L f).m = m L f := rfl

lemma generates : (data L f).Generates := (UData.initial L f).gen

lemma generated {p : Set (B.U L f)} {q : Set (B.U L f).log.M}
    (h : (B.U L f).Closed p q)
    (hb : ∀ a, (base L f).f a ∈ p) (hb' : ∀ n, (base L f).map n ∈ q)
    (hx : ∀ a, (x L f a : B.U L f) ∈ p) (hm : ∀ n, m L f n ∈ q) :
    (∀ z, z ∈ p) ∧ (∀ n, n ∈ q) :=
  generates L f h
    (Set.union_subset (Set.range_subset_iff.mpr hb) (Set.range_subset_iff.mpr hx))
    (Set.union_subset (Set.range_subset_iff.mpr hb') (Set.range_subset_iff.mpr hm))

lemma safe (h : B.Safe L) : (B.U L f).Safe L :=
  (base L f).safe h

variable {L f} {T : Tray}

/-- Maps out are determined on the generators, even when the target
does not have filtration length L. -/
lemma ext {φ ψ : (B.U L f).Hom T} (hb : φ.comp (base L f) = ψ.comp (base L f))
    (hx : ∀ a, φ.f0 (x L f a) = ψ.f0 (x L f a))
    (hm : ∀ n, φ.map (m L f n) = ψ.map (m L f n)) :
    φ = ψ :=
  (generates L f).ext (UData.ext hb hx hm)

section
variable (d : UData f T) (ha : T.At L)

lemma exists_lift (ha : T.At L) :
    ∃ φ, (data L f).map φ = d :=
  (UData.initial L f).lifts d ha

/-- Evaluate in a target at filtration length L. -/
def lift (ha : T.At L) : (B.U L f).Hom T :=
  (exists_lift d ha).choose

@[simp] lemma lift_data : (data L f).map (lift d ha) = d :=
  (exists_lift d ha).choose_spec

@[simp] lemma lift_under : (under L f).map (lift d ha) = d.toUBase :=
  congrArg UData.toUBase (lift_data d ha)

@[simp] lemma lift_base : (lift d ha).comp (base L f) = d.base :=
  UData.congr_base (lift_data d ha)

@[simp] lemma lift_residue : (lift d ha).res.comp (residue L f) = d.residue :=
  UData.congr_residue (lift_data d ha)

@[simp] lemma lift_x (a) : (lift d ha).f0 (x L f a) = d.x a :=
  UData.congr_x (lift_data d ha) a

@[simp] lemma lift_x_coe (a) : (lift d ha).f (x L f a) = d.x a :=
  congrArg GA.Piece.val (lift_x d ha a)

@[simp] lemma lift_m (n) : (lift d ha).map (m L f n) = d.m n :=
  UData.congr_m (lift_data d ha) n

@[simp] lemma lift_base_f (b) :
    (lift d ha).f ((base L f).f b) = d.base.f b :=
  Hom.congr_f (lift_base d ha) b

@[simp] lemma lift_base_f0 (b) :
    (lift d ha).f0 ((base L f).f0 b) = d.base.f0 b :=
  Hom.congr_f0 (lift_base d ha) b

@[simp] lemma lift_base_map (b) :
    (lift d ha).map ((base L f).map b) = d.base.map b :=
  Hom.congr_map (lift_base d ha) b

@[simp] lemma lift_residue_ring (a) :
    (lift d ha).res.ring ((residue L f).ring a) = d.residue.ring a :=
  PLRing.Hom.congr_ring (lift_residue d ha) a

@[simp] lemma lift_residue_map (a) :
    (lift d ha).res.map ((residue L f).map a) = d.residue.map a :=
  PLRing.Hom.congr_map (lift_residue d ha) a

lemma unique (φ : (B.U L f).Hom T) (e : (data L f).map φ = d) :
    φ = lift d ha :=
  (generates L f).ext (e.trans (lift_data d ha).symm)

lemma comp_lift {S : Tray} (ψ : T.Hom S) (k : S.At L) :
    ψ.comp (lift d ha) = lift (d.map ψ) k :=
  unique _ _ _ (by rw [UData.map_comp, lift_data])

end

@[simp] lemma lift_self : lift (data L f) (level L f) = .id (B.U L f) :=
  (unique _ _ _ (UData.map_id _)).symm

/-- Universal property. -/
@[expose]
def liftEquiv (ha : T.At L) : UData f T ≃ (B.U L f).Hom T where
  toFun d := lift d ha
  invFun := (data L f).map
  left_inv d := lift_data d ha
  right_inv _ := (unique _ _ _ rfl).symm

@[simp] lemma liftEquiv_apply (ha : T.At L) (d : UData f T) :
    liftEquiv ha d = lift d ha := rfl

@[simp] lemma liftEquiv_symm (ha : T.At L) (φ : (B.U L f).Hom T) :
    (liftEquiv ha).symm φ = (data L f).map φ := rfl

lemma exists_under (r : UBase f T) (ha : T.At L) :
    ∃ φ, (under L f).map φ = r := by
  obtain ⟨d, rfl⟩ := r.exists_data
  exact ⟨_, lift_under d ha⟩

end U
end
end OAI.NumberTheory.Transcendence.Tray

module

public import OAI.NumberTheory.Langlands.WireRows
public import OAI.NumberTheory.Langlands.Row.RowIso

/-!
# Label registers

`register L` is the row for a sensor, `enc L n` the encoding of its raw values.
`Codec` pairs a row with a label and such an encoding. The gates are implemented by
wire isos; coherence is easiest via their action on names.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

open Filter Topology Real
open scoped Ac

structure Codec where
  row : Row Wires
  dim : row.dim = 1
  lab : Lab kit
  enc : ∀ n, lab.seq n ≃ row.Raw n

namespace Codec

def one : Codec where
  row := 1
  dim := Row.dim_one
  lab := kit.unit
  enc _ := .refl _

def mul (C D : Codec) : Codec where
  row := C.row * D.row
  dim := by rw [Row.dim_mul, C.dim, D.dim, one_mul]
  lab := C.lab.prod D.lab
  enc n := (C.enc n).prodCongr (D.enc n)

def cls (C : Codec) (x : ∀ n, C.row.Raw n) : C.lab :=
  C.lab.cls (fun n => (C.enc n).symm (x n))

theorem cls_eq (C : Codec) {x y : ∀ n, C.row.Raw n} :
    C.cls x = C.cls y ↔ ∀ᶠ n in u.f, x n = y n :=
  C.lab.cls_eq_iff.trans (eventually_congr (Eventually.of_forall fun n =>
    (C.enc n).symm.injective.eq_iff))

theorem cls_enc (C : Codec) (x : ∀ n, C.lab.seq n) :
    C.cls (fun n => C.enc n (x n)) = C.lab.cls x :=
  congrArg _ (funext fun _ => Equiv.symm_apply_apply ..)

theorem same (C D : Codec) (h : IsoA C.row.obj D.row.obj) : C.row.Same D.row := by
  change (C.row.grade : LogGrade) = D.row.grade
  rw [← LogGrade.mk_repr C.row.grade, ← LogGrade.mk_repr D.row.grade, LogGrade.mk_eq]
  filter_upwards [card_iso h, C.row.raw_logCard, D.row.raw_logCard] with n hn e d
  change Nat.card (C.row.Raw n) = Nat.card (D.row.Raw n) at hn
  rw [C.dim, log_one, add_zero] at e
  rw [D.dim, log_one, add_zero] at d
  rw [← e, ← d, logCard, hn, logCard]

theorem rate_eq (C : Codec) : C.row.rate = scale.rate C.lab := by
  apply tendsto_nhds_unique C.row.tendsto_rate
  exact (scale.tendsto_rate C.lab).congr' (Eventually.of_forall fun n =>
    congrArg (· / scale.R n) (logCard_congr (C.enc n)))

def Reps (C D : Codec) (f : C.lab → D.lab) (t : ∀ n, C.row.Raw n → D.row.Raw n) : Prop :=
  ∀ x, D.cls (fun n => t n (x n)) = f (C.cls x)

def Implements (C D : Codec) (f : C.lab → D.lab) (w : C.row.Iso D.row) : Prop :=
  ∃ t, w.hom.Tracks t ∧ Reps C D f t

variable {C D E F : Codec} {f : C.lab → D.lab} {t : ∀ n, C.row.Raw n → D.row.Raw n}
variable {w : C.row.Iso D.row}

theorem Reps.id (C : Codec) : Reps C C id (fun _ => id) := fun _ => rfl

theorem Reps.unique (ht : Reps C D f t) {s} (hs : Reps C D f s) :
    ∀ᶠ n in u.f, t n = s n := by
  have h : ∀ᶠ n in u.f, ∀ x, t n x = s n x := u.eventually_forall.mpr fun x =>
    D.cls_eq.mp ((ht x).trans (hs x).symm)
  exact h.mono fun _ => funext

theorem Reps.seq (ht : Reps C D f t) {g s} (hs : Reps D E g s) :
    Reps C E (g ∘ f) (fun n => s n ∘ t n) :=
  fun x => (hs (fun n => t n (x n))).trans (congrArg g (ht x))

theorem Reps.left_inv (ht : Reps C D f t) {g s} (hs : Reps D C g s)
    (h : Function.LeftInverse g f) : ∀ᶠ n in u.f, Function.LeftInverse (s n) (t n) := by
  have hst := ht.seq hs
  rw [show g ∘ f = _root_.id from funext h] at hst
  exact (hst.unique (.id C)).mono fun _ e x => congrFun e x

theorem reps_enc {g} (hg : C.lab.Reps D.lab f g) :
    Reps C D f (fun n => D.enc n ∘ g n ∘ (C.enc n).symm) :=
  fun x => (D.cls_enc (fun n => g n ((C.enc n).symm (x n)))).trans (hg _).symm

theorem has_rep (C D : Codec) (e : C.lab.Gate D.lab) : ∃ t, Reps C D e t := by
  obtain ⟨g, hg⟩ := e.isMap
  exact ⟨_, reps_enc (g := fun n => g n) hg⟩

namespace Implements

theorem exists_iso (C D : Codec) (e : C.lab.Gate D.lab) : ∃ w, Implements C D e w := by
  obtain ⟨t, ht⟩ := has_rep C D e
  obtain ⟨s, hs⟩ := has_rep D C e.symm
  let w := ofPerm C.row.obj D.row.obj t s
    (ht.left_inv hs e.symm_apply_apply) (hs.left_inv ht e.apply_symm_apply)
  exact ⟨⟨w, C.same D w⟩, t, rfl, ht⟩

theorem tracks (hw : Implements C D f w) (ht : Reps C D f t) : w.hom.Tracks t :=
  let ⟨_, h, k⟩ := hw
  h.congr (k.unique ht)

theorem unique (hw : Implements C D f w) {v} (hv : Implements C D f v) : w = v :=
  let ⟨_, h, k⟩ := hw
  Row.Iso.ext (h.eq_refl (hv.tracks k))

theorem id (C : Codec) : Implements C C id (.refl _) := ⟨_, .aid _, .id _⟩

theorem seq (hw : Implements C D f w) {g v} (hv : Implements D E g v) :
    Implements C E (g ∘ f) (w.trans v) :=
  let ⟨_, h, k⟩ := hw
  let ⟨_, h', k'⟩ := hv
  ⟨_, h.seq h', k.seq k'⟩

theorem tensor (hw : Implements C D f w) {g v} (hv : Implements E F g v) :
    Implements (C.mul E) (D.mul F) (Prod.map f g) (w.mul v) :=
  let ⟨_, h, k⟩ := hw
  let ⟨_, h', k'⟩ := hv
  ⟨_, h.tensor h', fun x => Prod.ext (k (fun n => (x n).1)) (k' (fun n => (x n).2))⟩

theorem assoc (C D E : Codec) :
    Implements ((C.mul D).mul E) (C.mul (D.mul E))
      (Lab.Gate.assoc C.lab D.lab E.lab) (.mulAssoc ..) :=
  ⟨_, .tAssoc .., fun _ => rfl⟩

theorem braid (C D : Codec) :
    Implements (C.mul D) (D.mul C) (Lab.Gate.swap C.lab D.lab) (.mulComm ..) :=
  ⟨_, .tBraid .., fun _ => rfl⟩

theorem left (C : Codec) :
    Implements (one.mul C) C (Lab.Gate.unitProd C.lab) (.oneMul ..) :=
  ⟨_, .tLUnit .., fun _ => rfl⟩

theorem right (C : Codec) :
    Implements (C.mul one) C (Lab.Gate.prodUnit C.lab) (.mulOne ..) :=
  ⟨_, .tRUnit .., fun _ => rfl⟩

end Implements

def act (C D : Codec) (e : C.lab.Gate D.lab) : C.row.Iso D.row :=
  (Implements.exists_iso C D e).choose

theorem impl (C D : Codec) (e : C.lab.Gate D.lab) : Implements C D e (act C D e) :=
  (Implements.exists_iso C D e).choose_spec

theorem tracks (C D : Codec) (e : C.lab.Gate D.lab) {g} (hg : C.lab.Reps D.lab e g) :
    (act C D e).hom.Tracks (fun n => D.enc n ∘ g n ∘ (C.enc n).symm) :=
  (impl C D e).tracks (reps_enc hg)

end Codec

def col (L : Lab kit) : Wires :=
  Col.atom (fun n => Nat.card (L.seq n))

def code (L : Lab kit) (n : ℕ) : L.seq n ≃ (col L).Raw n :=
  Finite.equivFin _

lemma counts_col (L : Lab kit) :
    LogGrade.Counts (LogGrade.mk (fun n => logCard (L.seq n))) (col L) 1 where
  nonempty n := (code L n).symm.nonempty
  pos := one_pos
  valid := by
    refine ⟨_, (scale.tendsto_rate L).congr' ?_⟩
    filter_upwards [LogGrade.repr_mk (fun n => logCard (L.seq n))] with n hn
    rw [hn]
  eq := by
    filter_upwards [LogGrade.repr_mk (fun n => logCard (L.seq n))] with n hn
    rw [hn, mul_one, logCard, exp_log, Nat.card_congr (code L n)]
    exact_mod_cast (Nat.card_pos (α := (L.seq n)))

def codec (L : Lab kit) : Codec where
  lab := L
  row := ⟨col L, _, _, counts_col L⟩
  dim := (counts_col L).dim_eq
  enc := code L

/-- Sensor register on an internal label. -/
def register (L : Lab kit) : Row Wires := (codec L).row

def enc (L : Lab kit) (n : ℕ) : L.seq n ≃ (register L).Raw n := (codec L).enc n

lemma register_dim (L : Lab kit) : (register L).dim = 1 := (codec L).dim

lemma register_rate (L : Lab kit) : (register L).rate = scale.rate L := (codec L).rate_eq

def gate {L M : Lab kit} (e : L.Gate M) : (register L).Iso (register M) :=
  Codec.act (codec L) (codec M) e

lemma gate_tracks {L M : Lab kit} (e : L.Gate M) {g} (hg : L.Reps M e g) :
    (gate e).hom.Tracks (fun n => enc M n ∘ g n ∘ (enc L n).symm) :=
  Codec.tracks _ _ _ hg

def joinIso (L M : Lab kit) :
    (register L * register M).Iso (register (L.prod M)) :=
  Codec.act ((codec L).mul (codec M)) (codec (L.prod M)) (.refl _)

lemma joinIso_tracks (L M : Lab kit) :
    (joinIso L M).hom.Tracks
      (fun n => enc (L.prod M) n ∘ Prod.map (enc L n).symm (enc M n).symm) :=
  Codec.tracks ((codec L).mul (codec M)) (codec (L.prod M)) (.refl _) (g := fun _ => id)
    (fun _ => rfl)

def emptyIso : Row.Iso 1 (register kit.unit) :=
  Codec.act Codec.one (codec kit.unit) (.refl _)

lemma emptyIso_tracks :
    emptyIso.hom.Tracks (fun n => enc kit.unit n) :=
  Codec.tracks Codec.one (codec kit.unit) (.refl _) (g := fun _ => id) (fun _ => rfl)

end OAI.NumberTheory.Langlands.WeightMonodromy.Thread

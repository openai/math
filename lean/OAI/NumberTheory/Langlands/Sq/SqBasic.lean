module

public import OAI.NumberTheory.Langlands.Sq.Sq
public import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.Sb.Prod

/-!
# Calculations with subquotient relations

* Arbitrary `q : Sq X Y` presents Y as an interval, via
  `q.proj : Mor q.hi.obj Y` epic with kernel the low cut.
* Thus every subquotient relation is a span. `q.pull` is an order isomorphism
  onto the interval, with inverse `q.push`.
* The canonical presentation of an interval with ends L ≤ H in Sb X
  is `Sq.interval L H : Sq X (Sq.piece L H)`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Sq

open scoped Ac

variable {C : Ac} [Abel C] {X Y Z W : C}
variable (q : Sq X Y)

theorem has_zero : q.has 0 0 := by simp [has]

theorem has_add {x x' y y'} (h : q.has x y) (h' : q.has x' y') :
    q.has (x+x') (y+y') := by
  have e : bip.pair (x+x') (y+y') = bip.pair x y + bip.pair x' y' := by
    apply bip.el_ext <;> simp
  rw [has, e]
  exact q.rel.add_mem h h'

theorem has_neg {x y} (h : q.has x y) : q.has (-x) (-y) := by
  have e : bip.pair (-x) (-y) = -bip.pair x y := by
    apply bip.el_ext <;> simp
  rw [has, e]
  exact q.rel.neg_mem h

theorem has_sub {x x' y y'} (h : q.has x y) (h' : q.has x' y') :
    q.has (x-x') (y-y') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact q.has_add h (q.has_neg h')

theorem in_hi {x y} (h : q.has x y) : x ∈ q.hi := q.mem_hi.mpr ⟨_, h⟩

theorem mem_pull_iff {x y} (h : q.has x y) (V : Sb Y) :
    x ∈ q.pull V ↔ y ∈ V := by
  rw [mem_pull]
  exact ⟨fun ⟨_, hy, hx⟩ => q.uniq hx h ▸ hy, fun hy => ⟨_, hy, h⟩⟩

theorem in_push {x y U} (hx : x ∈ U) (h : q.has x y) : y ∈ q.push U :=
  q.mem_push.mpr ⟨_, hx, h⟩

theorem pull_mono : Monotone q.pull := by
  intro U V h x hx
  obtain ⟨y, hy, he⟩ := q.mem_pull.mp hx
  exact q.mem_pull.mpr ⟨y, h hy, he⟩

theorem push_mono : Monotone q.push := by
  intro U V h y hy
  obtain ⟨x, hx, he⟩ := q.mem_push.mp hy
  exact q.in_push (h hx) he

theorem lo_le_hi : q.lo ≤ q.hi := q.pull_mono bot_le

theorem lo_le_pull (V : Sb Y) : q.lo ≤ q.pull V := q.pull_mono bot_le

theorem pull_le_hi (V : Sb Y) : q.pull V ≤ q.hi := q.pull_mono le_top

@[simp]
theorem push_pull (V : Sb Y) : q.push (q.pull V) = V := by
  ext y
  rw [mem_push]
  constructor
  · rintro ⟨x, hx, he⟩
    exact (q.mem_pull_iff he _).mp hx
  · intro hy
    obtain ⟨x, he⟩ := q.exists_has y
    exact ⟨_, (q.mem_pull_iff he _).mpr hy, he⟩

theorem pull_le_pull {U V : Sb Y} : q.pull U ≤ q.pull V ↔ U ≤ V :=
  ⟨fun h => by simpa using q.push_mono h, fun h => q.pull_mono h⟩

theorem pull_injective : Function.Injective q.pull :=
  Function.LeftInverse.injective q.push_pull

@[simp]
theorem push_hi : q.push q.hi = ⊤ := q.push_pull _

@[simp]
theorem push_lo : q.push q.lo = ⊥ := q.push_pull _

@[simp]
theorem push_top : q.push ⊤ = ⊤ :=
  top_unique (q.push_hi.ge.trans (q.push_mono le_top))

@[simp]
theorem push_bot : q.push ⊥ = ⊥ :=
  bot_unique ((q.push_mono bot_le).trans q.push_lo.le)

theorem push_le_iff {U : Sb X} {V : Sb Y} : q.push U ≤ V ↔ U ⊓ q.hi ≤ q.pull V := by
  constructor
  · rintro h x ⟨hx, hx'⟩
    obtain ⟨y, he⟩ := q.mem_hi.mp hx'
    exact (q.mem_pull_iff he _).mpr (h (q.in_push hx he))
  · intro h y hy
    obtain ⟨x, hx, he⟩ := q.mem_push.mp hy
    exact (q.mem_pull_iff he _).mp (h ⟨hx, q.in_hi he⟩)

theorem pull_push (U : Sb X) : q.pull (q.push U) = U ⊓ q.hi ⊔ q.lo := by
  refine le_antisymm ?_ (sup_le (q.push_le_iff.mp le_rfl) (q.lo_le_pull _))
  intro x hx
  obtain ⟨y, hy, he⟩ := q.mem_pull.mp hx
  obtain ⟨x', hx', he'⟩ := q.mem_push.mp hy
  refine ⟨x', ⟨hx', q.in_hi he'⟩, x-x', q.mem_lo.mpr ?_, add_sub_cancel _ _⟩
  simpa using q.has_sub he he'

theorem pull_push_of_mem {U : Sb X} (hl : q.lo ≤ U) (hu : U ≤ q.hi) :
    q.pull (q.push U) = U := by
  rw [pull_push, inf_eq_left.mpr hu, sup_eq_left.mpr hl]

theorem push_inf_pull (U : Sb X) (V : Sb Y) :
    q.push (U ⊓ q.pull V) = q.push U ⊓ V := by
  apply le_antisymm
  · exact le_inf (q.push_mono inf_le_left) ((q.push_mono inf_le_right).trans_eq (q.push_pull V))
  · rintro y ⟨hy, hy'⟩
    obtain ⟨x, hx, he⟩ := q.mem_push.mp hy
    exact q.in_push ⟨hx, (q.mem_pull_iff he _).mpr hy'⟩ he

/-- The isomorphism of cuts. -/
def cuts : Sb Y ≃o Set.Icc q.lo q.hi where
  toFun V := ⟨q.pull V, q.lo_le_pull _, q.pull_le_hi _⟩
  invFun U := q.push U.1
  left_inv := q.push_pull
  right_inv U := Subtype.ext (q.pull_push_of_mem U.2.1 U.2.2)
  map_rel_iff' := q.pull_le_pull

theorem pull_inf (U V : Sb Y) : q.pull (U ⊓ V) = q.pull U ⊓ q.pull V :=
  congrArg Subtype.val (q.cuts.map_inf U V)

theorem pull_sup (U V : Sb Y) : q.pull (U ⊔ V) = q.pull U ⊔ q.pull V :=
  congrArg Subtype.val (q.cuts.map_sup U V)

theorem seq_pull (r : Sq Y Z) (V : Sb Z) : (q.seq r).pull V = q.pull (r.pull V) := by
  ext
  rw [mem_pull, mem_pull]
  constructor
  · rintro ⟨z, hz, he⟩
    obtain ⟨y, h1, h2⟩ := (q.seq_has r).mp he
    exact ⟨y, r.mem_pull.mpr ⟨_, hz, h2⟩, h1⟩
  · rintro ⟨y, hy, h1⟩
    obtain ⟨z, hz, h2⟩ := r.mem_pull.mp hy
    exact ⟨z, hz, (q.seq_has r).mpr ⟨_, h1, h2⟩⟩

theorem seq_push (r : Sq Y Z) (U : Sb X) : (q.seq r).push U = r.push (q.push U) := by
  ext
  rw [mem_push, mem_push]
  constructor
  · rintro ⟨x, hx, he⟩
    obtain ⟨y, h1, h2⟩ := (q.seq_has r).mp he
    exact ⟨y, q.in_push hx h1, h2⟩
  · rintro ⟨y, hy, h2⟩
    obtain ⟨x, hx, h1⟩ := q.mem_push.mp hy
    exact ⟨x, hx, (q.seq_has r).mpr ⟨_, h1, h2⟩⟩

theorem seq_lo (r : Sq Y Z) : (q.seq r).lo = q.pull r.lo := q.seq_pull r ⊥

theorem seq_hi (r : Sq Y Z) : (q.seq r).hi = q.pull r.hi := q.seq_pull r ⊤

@[simp]
theorem refl_seq : (refl X).seq q = q := by ext; simp [seq_has]

@[simp]
theorem seq_refl : q.seq (refl Y) = q := by ext; simp [seq_has]

theorem seq_assoc (r : Sq Y Z) (s : Sq Z W) :
    (q.seq r).seq s = q.seq (r.seq s) := by
  ext
  simp only [seq_has]
  exact ⟨fun ⟨z, ⟨y, h, k⟩, l⟩ => ⟨y, h, z, k, l⟩,
    fun ⟨y, h, z, k, l⟩ => ⟨z, ⟨y, h, k⟩, l⟩⟩

@[simp]
theorem prod_pull (r : Sq Z W) (U : Sb Y) (V : Sb W) :
    (q.prod r).pull (U.prod V) = (q.pull U).prod (r.pull V) := by
  ext
  simp only [Sb.mem_prod, mem_pull, prod_has]
  constructor
  · rintro ⟨p, ⟨hy, hw⟩, h, k⟩
    exact ⟨⟨_, hy, h⟩, ⟨_, hw, k⟩⟩
  · rintro ⟨⟨y, hy, h⟩, ⟨w, hw, k⟩⟩
    exact ⟨bip.pair y w, by simp [hy, hw, h, k]⟩

@[simp]
theorem prod_push (r : Sq Z W) (U : Sb X) (V : Sb Z) :
    (q.prod r).push (U.prod V) = (q.push U).prod (r.push V) := by
  ext
  simp only [Sb.mem_prod, mem_push, prod_has]
  constructor
  · rintro ⟨p, ⟨hx, hz⟩, h, k⟩
    exact ⟨⟨_, hx, h⟩, ⟨_, hz, k⟩⟩
  · rintro ⟨⟨x, hx, h⟩, ⟨z, hz, k⟩⟩
    exact ⟨bip.pair x z, by simp [hx, hz, h, k]⟩

@[simp]
theorem prod_hi (r : Sq Z W) : (q.prod r).hi = q.hi.prod r.hi := by
  simpa only [Sb.prod_top_top, pull_top] using q.prod_pull r ⊤ ⊤

@[simp]
theorem prod_lo (r : Sq Z W) : (q.prod r).lo = q.lo.prod r.lo := by
  simpa only [Sb.prod_bot_bot, pull_bot] using q.prod_pull r ⊥ ⊥

section span
variable {i : Mor X Y} {p : Mor X Z} (hi : i.Monic) (hp : p.Epic)

theorem span_pull (V : Sb Z) : (span i p hi hp).pull V = i.push (p.pull V) := by
  ext
  rw [mem_pull, Mor.mem_push]
  constructor
  · rintro ⟨z, hz, he⟩
    obtain ⟨x, hx, rfl⟩ := span_has.mp he
    exact ⟨x, hz, hx⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨p x, hx, span_has.mpr ⟨x, rfl, rfl⟩⟩

theorem span_push (U : Sb Y) : (span i p hi hp).push U = p.push (i.pull U) := by
  ext
  rw [mem_push, Mor.mem_push]
  constructor
  · rintro ⟨y, hy, he⟩
    obtain ⟨x, rfl, hx⟩ := span_has.mp he
    exact ⟨x, hy, hx⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨i x, hx, span_has.mpr ⟨x, rfl, rfl⟩⟩

theorem span_lo : (span i p hi hp).lo = i.push p.ker := by rw [lo, span_pull, Mor.pull_bot]

theorem span_hi : (span i p hi hp).hi = i.range := by rw [Sq.hi, span_pull, Mor.pull_top, Mor.push_top]

end span

section epi
variable {f : Mor X Y} (hf : f.Epic)

theorem epi_pull (V : Sb Y) : (epi f hf).pull V = f.pull V := by
  ext
  simp [mem_pull]

theorem epi_push (U : Sb X) : (epi f hf).push U = f.push U := by
  ext
  simp [mem_push, Mor.mem_push]

@[simp] theorem epi_lo : (epi f hf).lo = f.ker := by rw [lo, epi_pull, Mor.pull_bot]

@[simp] theorem epi_hi : (epi f hf).hi = ⊤ := by rw [hi, epi_pull, Mor.pull_top]

end epi

set_option backward.isDefEq.respectTransparency.types false in
@[simp] theorem refl_pull (U : Sb X) : (refl X).pull U = U := by simp [refl, epi_pull]

set_option backward.isDefEq.respectTransparency.types false in
@[simp] theorem refl_push (U : Sb X) : (refl X).push U = U := by simp [refl, epi_push]

@[simp] theorem refl_lo (X : C) : (refl X).lo = ⊥ := refl_pull _

@[simp] theorem refl_hi (X : C) : (refl X).hi = ⊤ := refl_pull _

/-- Subquotient in the direction opposite a monic. -/
def mono (i : Mor Y X) (h : i.Monic) : Sq X Y :=
  span i (aid Y) h (fun y => ⟨y, by simp⟩)

section mono
variable {i : Mor Y X} (h : i.Monic)

set_option backward.isDefEq.respectTransparency.types false in
@[simp] theorem mono_has {x y} : (mono i h).has x y ↔ i y = x := by simp [mono, span_has]

theorem mono_pull (V : Sb Y) : (mono i h).pull V = i.push V := by
  erw [mono, span_pull, Mor.aid_pull]

theorem mono_push (U : Sb X) : (mono i h).push U = i.pull U := by
  erw [mono, span_push, Mor.aid_push]

@[simp] theorem mono_lo : (mono i h).lo = ⊥ := by rw [lo, mono_pull, Mor.push_bot]

@[simp] theorem mono_hi : (mono i h).hi = i.range := by rw [hi, mono_pull, Mor.push_top]

end mono

theorem exists_proj :
    ∃ f : Mor q.hi.obj Y, ∀ x y, q.has (q.hi.incl x) y ↔ f x = y := by
  let S := (bip.map q.hi.incl (aid Y)).pull q.rel
  have hs x y : bip.pair x y ∈ S ↔ q.has (q.hi.incl x) y := by simp [S]
  have h : S.IsGraph := by
    intro x
    obtain ⟨y, hy⟩ := q.mem_hi.mp (q.hi.incl_mem x)
    exact ⟨y, (hs x y).mpr hy, fun y' h => q.uniq ((hs x y').mp h) hy⟩
  obtain ⟨f, hf⟩ := h.exists_graph
  exact ⟨f, fun x y => by rw [← hs, ← hf]; simp⟩

/-- Canonical projection from domain to target. -/
def proj : Mor q.hi.obj Y := q.exists_proj.choose

theorem has_incl (x y) : q.has (q.hi.incl x) y ↔ q.proj x = y :=
  q.exists_proj.choose_spec x y

theorem has_proj (x) : q.has (q.hi.incl x) (q.proj x) := (q.has_incl ..).mpr rfl

theorem proj_epic : q.proj.Epic := by
  intro y
  obtain ⟨x, hx⟩ := q.exists_has y
  obtain ⟨z, rfl⟩ := Sb.mem_iff.mp (q.in_hi hx)
  exact ⟨z, (q.has_incl _ _).mp hx⟩

theorem span_proj :
    span q.hi.incl q.proj q.hi.incl_monic q.proj_epic = q := by
  ext x y
  rw [span_has]
  constructor
  · rintro ⟨z, rfl, rfl⟩
    exact q.has_proj z
  · intro h
    obtain ⟨z, rfl⟩ := Sb.mem_iff.mp (q.in_hi h)
    exact ⟨z, rfl, (q.has_incl _ _).mp h⟩

theorem pull_eq (V : Sb Y) : q.pull V = q.hi.incl.push (q.proj.pull V) := by
  rw [← span_pull q.hi.incl_monic q.proj_epic, q.span_proj]

theorem push_eq (U : Sb X) : q.push U = q.proj.push (q.hi.incl.pull U) := by
  rw [← span_push q.hi.incl_monic q.proj_epic, q.span_proj]

theorem ker_proj : q.proj.ker = q.hi.incl.pull q.lo := by
  conv_rhs => arg 2; rw [lo, q.pull_eq]
  rw [q.hi.incl_monic.pull_push, Mor.pull_bot]

/-- The quotient H/L (by intersection in case they aren't nested). -/
@[instance_reducible]
def piece (L H : Sb X) : C := (H.incl.pull L).quot

/-- Canonical subquotient relation with given endpoints. -/
def interval (L H : Sb X) : Sq X (piece L H) :=
  span H.incl (H.incl.pull L).proj H.incl_monic (H.incl.pull L).proj_epic

@[simp]
theorem interval_hi (L H : Sb X) : (interval L H).hi = H := by
  rw [interval, span_hi, Sb.range_incl]

theorem interval_lo {L H : Sb X} (h : L ≤ H) : (interval L H).lo = L := by
  rw [interval, span_lo, Sb.ker_proj, Mor.push_pull, Sb.range_incl, inf_eq_left.mpr h]

end OAI.NumberTheory.Langlands.Sq

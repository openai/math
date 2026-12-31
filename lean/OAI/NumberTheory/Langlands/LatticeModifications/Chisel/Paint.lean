module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chisel.Advice
public import OAI.NumberTheory.Langlands.LatticeModifications.Station.Chisel
public import OAI.NumberTheory.Langlands.LatticeModifications.BoxCourt

/-!
# Painting a single-slot pose
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Chisel
open FieldSetup FieldSetup.Scope.Quake Filter _root_.Topology MGL
set_option autoImplicit false

universe u

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type u} {U : UFrame I}
  {r : Station I l y} {A : Badges}

section

variable {q : l.Quake}

def Cool (x : q.Pair) (n : ℕ) := ∀ s, (x.string s).Bounded n

lemma Cool.mono {x : q.Pair} {m n : ℕ} (h : Cool x m) (hle : m ≤ n) :
    Cool x n := fun _ => (h _).weaken (by exact_mod_cast hle)


lemma Sound.cool {c} (hq : Sound q c) {r : S.Reading} {X : q.Loupe r} {z}
    (hz : q.shape.Clear r p (p * c) z)
    {x : q.Pair} (hx : x ∈ X.shell z) (n : ℕ) :
    Cool x n ↔ Cool X.center n := by
  have hc : c ≤ p * c := le_mul_of_one_le_left hq.toll.1 (by exact_mod_cast p.prop.one_lt.le)
  have h : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, t + c ≤ z i := by
    refine eventually_all.mpr fun i => ?_
    have hp : 0 < z i - c := sub_pos.mpr (hc.trans_lt (hz.pos i))
    exact ((eventually_le_nhds hp).filter_mono nhdsWithin_le_nhds).mono fun _ h =>
      le_sub_iff_add_le.mp h
  obtain ⟨t,ht,h'⟩ := ((eventually_mem_nhdsWithin).and h).exists
  change 0 < t at ht
  refine Iff.symm (forall_congr' fun s => ?_)
  exact ((hq.axis.coarse hq.toll hz hx s ht h').lat _).bounded_iff ht

end

variable {k : ℕ}

structure Paint (S : FieldSetup F) (Z : Finset ℕ) (k : ℕ) where
  label : AutoSpace S.n F
  offset : Badge → Offset S.n F
  single : Z = {k}

namespace Paint

variable {v : Venue l y} {Z : Finset ℕ} (w : Paint S Z k)

def here : Z := ⟨k,by rw [w.single]; simp⟩

lemma eq_here (j : Z) : j = w.here :=
  Subtype.ext (Finset.mem_singleton.mp (show j.val ∈ ({k} : Finset ℕ) from w.single ▸ j.2))

def pose (x : (v.quake k).Pair) : v.Pose Z where
  pair j := by rw [w.eq_here j]; exact dye x w.label
  offset := w.offset

lemma pair (x : (v.quake k).Pair) :
    (w.pose x).pair w.here = dye x w.label := rfl

lemma pose_label (x : (v.quake k).Pair) :
    (w.pose x).label = fun _ => w.label := by
  funext j; rw [w.eq_here j]; rfl

lemma pose_eq (P : v.Pose Z) (hl : P.label w.here = w.label) (ho : P.offset = w.offset) :
    w.pose (P.pair w.here) = P := by
  refine Venue.Pose.ext (funext fun j => ?_) ho.symm
  erw [w.eq_here j,w.pair]
  exact Pair.ext rfl hl.symm

variable (w : Paint S A.slots k)

def Level (n : ℕ) :=
  ∀ b ∈ A, (Offset.adel (w.offset b))⁻¹ • w.label ∈ S.levels n

lemma court {n} (hw : w.Level n) {x : (v.quake k).Pair} (hx : Cool x n) :
    v.Court A n (w.pose x) where
  bound j := by rw [w.eq_here j]; exact hx
  level b hb := by rw [w.pose_label]; exact hw b hb

end Paint

variable (w : Station.ArchFiber S I) (hs : A.slots = {k})

def paint (i : I) : Paint S A.slots k := ⟨w.label i,w.offset i,hs⟩

lemma Permit.paint_iff {X : Plinth r.v k} {β R} (h : Permit U X β R)
    (i : I) (T : r.poses A i → Prop) :
    (∀ P, ⟨i,P⟩ ∈ w.restrict r A k R → T P) ↔
      ∀ x ∈ R i, T ((paint w hs i).pose x) := by
  constructor
  · intro h' x hx
    let a := paint w hs i
    exact h' _ ⟨a.here.2,rfl,rfl,h.dye i hx a.label⟩
  · rintro h' P ⟨hk,hl,ho,hP⟩
    rw [← (paint w hs i).pose_eq P hl ho]
    exact h' _ hP

lemma permit_cool {X : Plinth r.v k} (hx : X.Good U (r.v0.tariff k)) {β}
    (hb : ∀ᶠ i in U.f, 0 < β i)
    (hq : ∀ᶠ i in U.f, Sound ((r.v i).quake k) (r.v0.quake k).toll)
    (hw : w.Valid U A) :
    ∃ n, (∀ᶠ i in U.f, (paint w hs i).Level n) ∧
      ∀ R, Permit U X β R → ∀ᶠ i in U.f, ∀ x ∈ R i, Cool x n := by
  obtain ⟨m,hm⟩ := hx.root
  obtain ⟨n,hn⟩ := hw
  refine ⟨max m n,?_,fun R h => ?_⟩
  · filter_upwards [hn] with i hi b hbi
    exact S.levels.subset (le_max_right ..) (hi b hbi)
  · obtain ⟨z,hz,ht⟩ := h.subset
    filter_upwards [hm,hb,hq,ht] with i hi hb hq ht x hx'
    obtain ⟨X',he,ht'⟩ := hi
    obtain ⟨Y,he',hm'⟩ := ht hx'
    cases Option.some.inj (he.symm.trans he')
    have clear := hx.setBack.clear (fun ho =>
      ((r.v0.quake k).tariff_of_ordinary ho).le) (X.goodCone.smul_mem hb hz)
    exact ((hq.cool clear hm' m).mpr ht'.bound).mono (le_max_left ..)

end OAI.NumberTheory.Langlands.LatticeModifications.Chisel

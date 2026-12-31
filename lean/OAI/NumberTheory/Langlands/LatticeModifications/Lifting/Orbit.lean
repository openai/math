module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Dynamics

/-!
# Extending evaluations

Safe markers and the orbit extension principle.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting

open scoped Ac

open ArithmeticIntersections Arith

variable {R : Arith} {X : R.G} {T : R.C}
    {v : R.Place} {W : Form X}
    {A B C D : Shell X}

/-- Lifts of identity. -/
structure Over (A B : Shell X) where
  f : Mor A.obj B.obj
  map : A.map B f = aid X

namespace Over

theorem ext (i j : Over A B) : i.f = j.f :=
  A.ext B (i.map.trans j.map.symm)

def refl (A : Shell X) : Over A A := ⟨_, A.map_aid⟩

def seq (i : Over A B) (j : Over B C) : Over A C :=
  ⟨i.f ≫ₐ j.f, by rw [A.map_seq B C,i.map,j.map,Mor.seq_aid]⟩

theorem triangle (i : Over A B) (j : Over B C) (k : Over A C) :
    i.f ≫ₐ j.f = k.f := (i.seq j).ext k

def ofLE (h : A.form ≤ B.form) : Over A B :=
  ⟨_, ((A.le).mp h).choose_spec⟩

def twist (A : Shell X) (v : R.Place) {d} (h : 0 ≤ d) :
    Over A (A.twist v d) :=
  ofLE (by rw [A.form_twist]; exact Toll.aid_iff.mp (Toll.id h))

end Over

/-- Restriction to lower twist. -/
structure Safe (v : R.Place) (T : R.C) : Prop where
  lift {X : R.G} (A : Shell X) (d) (h : 0 ≤ d) (x : Mor A.obj T) :
    ∃ y, (Over.twist A v h).f ≫ₐ y = x
  inj {X : R.G} (A : Shell X) (d) (h : 0 ≤ d)
      {x y : Mor (A.twist v d).obj T} :
    (Over.twist A v h).f ≫ₐ x = (Over.twist A v h).f ≫ₐ y → x = y
  epi {X : R.G} (A : Shell X) (d) (h : 0 ≤ d)
      {x : Mor (A.twist v d).obj T} :
    x.Epic → ((Over.twist A v h).f ≫ₐ x).Epic

theorem Kin.pad (h : Kin v A.form B.form) :
    ∃ d ≥ 0, Nonempty (Over B (A.twist v d)) :=
  let ⟨d,hd,l⟩ := h.symm.upper
  ⟨d,hd,⟨.ofLE (by rw [A.form_twist]; exact l)⟩⟩

theorem Kin.twist (h : Kin v W A.form) (d) :
    Kin v W (A.twist v d).form := by rw [A.form_twist]; exact h.shift _

theorem Kin.high (a : Kin v W A.form) (b : Kin v W B.form) :
    ∃ C : Shell X, Kin v W C.form ∧ Nonempty (Over A C) ∧ Nonempty (Over B C) :=
  let ⟨d,hd,k⟩ := (a.symm.trans b).pad
  ⟨_, a.twist d, ⟨.twist A v hd⟩, k⟩

theorem Kin.low (a : Kin v W A.form) (b : Kin v W B.form) :
    ∃ C : Shell X, Kin v W C.form ∧ Nonempty (Over C A) ∧ Nonempty (Over C B) := by
  obtain ⟨d,hd,l⟩ := (a.symm.trans b).lower
  refine ⟨_, b.twist (-d), ⟨.ofLE ?_⟩, ⟨.ofLE ?_⟩⟩ <;> rw [B.form_twist]
  · exact l
  · exact (Form.shift_mono _ le_rfl (neg_nonpos.mpr hd)).trans_eq (Form.shift_zero ..)

namespace Safe

variable (h : Safe v T)
include h

theorem surj (a : Kin v A.form B.form) (i : Over A B) (x : Mor A.obj T) :
    ∃ y, i.f ≫ₐ y = x := by
  obtain ⟨d,hd,⟨j⟩⟩ := a.pad
  obtain ⟨y,e⟩ := h.lift A d hd x
  exact ⟨j.f ≫ₐ y, by rw [← Mor.seq_assoc,i.triangle j (.twist A v hd),e]⟩

theorem ext (a : Kin v W A.form) (b : Kin v W B.form) (i : Over A B)
    {x y : Mor B.obj T} (e : i.f ≫ₐ x = i.f ≫ₐ y) : x = y := by
  obtain ⟨d,hd,⟨j⟩⟩ := (a.symm.trans b).pad
  have r := b.symm.trans (a.twist d)
  obtain ⟨x,rfl⟩ := h.surj r j x
  obtain ⟨y,rfl⟩ := h.surj r j y
  rw [← Mor.seq_assoc, ← Mor.seq_assoc,i.triangle j (.twist A v hd)] at e
  rw [h.inj _ _ _ e]

theorem restrict (a : Kin v W A.form) (b : Kin v W B.form) (i : Over A B)
    {x : Mor B.obj T} (e : x.Epic) : (i.f ≫ₐ x).Epic := by
  obtain ⟨d,hd,⟨j⟩⟩ := (a.symm.trans b).pad
  obtain ⟨y,rfl⟩ := h.surj (b.symm.trans (a.twist d)) j x
  rw [← Mor.seq_assoc,i.triangle j (.twist A v hd)]
  exact h.epi _ _ _ (.of_seq e)

theorem orbit (a : Kin v W A.form) (x : Mor A.obj T) :
    ∃ O : Orbit v W T, O.q A = x := by
  have loc (B : Shell X) : ∃ y : Mor B.obj T, Kin v W B.form →
      ∀ {D} (i : Over D A) (j : Over D B), j.f ≫ₐ y = i.f ≫ₐ x := by
    by_cases b : Kin v W B.form
    · obtain ⟨C,c,⟨k⟩,⟨l⟩⟩ := a.high b
      obtain ⟨z,e⟩ := h.surj (a.symm.trans c) k x
      exact ⟨_, fun _ _ i j => show j.f ≫ₐ l.f ≫ₐ z = i.f ≫ₐ x by
        rw [← e, ← Mor.seq_assoc,← Mor.seq_assoc,j.triangle l (i.seq k)]
        rfl⟩
    · exact ⟨0,fun p => False.elim (b p)⟩
  choose q m using loc
  refine ⟨⟨q,?_⟩, ?_⟩
  · intro B C b c f hf
    obtain ⟨D,d,⟨i⟩,⟨j⟩⟩ := a.low b
    exact h.ext d b j ((Mor.seq_assoc ..).symm.trans
      ((m C c i (j.seq ⟨f,hf⟩)).trans (m B b i j).symm))
  · exact ((Mor.aid_seq _).symm.trans (m A a (.refl A) (.refl A))).trans (Mor.aid_seq _)

end Safe

namespace Orbit

variable (O : Orbit v W T)

theorem over (a : Kin v W A.form) (b : Kin v W B.form) (i : Over A B) :
    i.f ≫ₐ O.q B = O.q A :=
  O.compat a b _ i.map

theorem epic (h : Safe v T) (a : Kin v W A.form) (e : (O.q A).Epic)
    (b : Kin v W B.form) : (O.q B).Epic := by
  obtain ⟨D,d,⟨i⟩,⟨j⟩⟩ := a.high b
  rw [← O.over b d j]
  rw [← O.over a d i] at e
  exact h.restrict b d j (.of_seq e)

/-- Two tests from same source. -/
theorem compare (b : Kin v W B.form) (c : Kin v W C.form)
    {f : Mor A.obj B.obj} {g : Mor A.obj C.obj} (eq : A.map B f = A.map C g) :
    f ≫ₐ O.q B = g ≫ₐ O.q C := by
  obtain ⟨D,d,⟨i⟩,⟨j⟩⟩ := b.high c
  have e := A.ext D (f := f ≫ₐ i.f) (g := g ≫ₐ j.f) (by
    rw [A.map_seq B D,A.map_seq C D,i.map,j.map,eq])
  rw [← O.over b d i, ← O.over c d j, ← Mor.seq_assoc, e,Mor.seq_assoc]

/-- One test suffices. -/
theorem acts (h : Safe v T) (a : Kin v W A.form) (b : Kin v W B.form)
    {g z} {f : Mor A.obj B.obj} (m : A.map B f = g)
    (sq : f ≫ₐ O.q B = O.q A ≫ₐ z) : O.Acts g z := by
  intro C D c d f' m'
  obtain ⟨E,l,⟨i⟩,⟨j⟩⟩ := a.low c
  refine h.ext l c j ?_
  have k : E.map D (j.f ≫ₐ f') = E.map B (i.f ≫ₐ f) := by
    rw [E.map_seq C D,E.map_seq A B,i.map,j.map,m,m']
  rw [← Mor.seq_assoc, O.compare d b k, Mor.seq_assoc,sq,
    ← Mor.seq_assoc,O.over l a,← Mor.seq_assoc,O.over l c]

end Orbit

private theorem ses {U V : R.C} {i : Mor U V} {q : Mor V T}
    (hi : i.Monic) (e : i ≫ₐ q = 0) (hq : q.Epic)
    (r : R.rk V = R.rk U + R.rk T)
    (d : R.deg V = R.deg U + R.deg T) :
    ShortExactA i q := by
  let f := q.exact_ker.lift q.ker.incl_monic i e
  have k : f ≫ₐ q.ker.incl = i := q.exact_ker.lift_seq ..
  have s : ShortExactA q.ker.incl q := ⟨q.ker.incl_monic,q.exact_ker,hq⟩
  have t : ShortExactA f f.range.proj :=
    ⟨.of_seq (g := q.ker.incl) (by rwa [k]), f.exact_range,f.range.proj_epic⟩
  have : IsTorsion f.range.quot :=
    R.rk_eq_zero.mp (by linarith only [r,R.rk_exact s,R.rk_exact t])
  have z : IsZeroA f.range.quot :=
    R.deg_eq_zero.mp (by linarith only [d,R.deg_exact s,R.deg_exact t])
  have b := t.2.epic_iff.mpr (z.eq_to _)
  exact ⟨hi,k ▸ (ExactA.epi_seq b).mpr s.2,hq⟩

namespace Orbit

/-- One presentation. -/
def Dry (O : Orbit v W T) (k : ℝ) (δ : Mor X X) : Prop :=
  ∃ A : Shell X, Kin v W A.form ∧ ∃ i, A.map (A.twist v k) i = δ ∧
    ShortExactA i (O.q (A.twist v k))

namespace Dry

variable {O : Orbit v W T} {k : ℝ} {δ} (p : O.Dry k δ)
include p

omit p in
theorem rk (A : Shell X) : R.rank X = R.rk A.obj := A.bundle.rank_eq_rk

omit p in
theorem shift (A : Shell X) (hv : v.weight = 1) (k) :
    R.deg (A.twist v k).obj = R.deg A.obj + k * R.rank X :=
  (R.deg_tensor (v.line k) A.obj).trans (by
    rw [Shell.rk_line, Shell.deg_line hv, rk A, one_mul])

theorem rank_zero : R.rk T = 0 := by
  obtain ⟨A,_,i,_,s⟩ := p
  linarith only [R.rk_exact s,rk A,rk (A.twist v k)]

theorem deg (hv : v.weight = 1) : k * R.rank X = R.deg T := by
  obtain ⟨A,_,i,_,s⟩ := p
  linarith only [R.deg_exact s,shift A hv k]

theorem total [Compatible R] (t : R.SlopeTilt) (hv : v.weight = 1) :
    k * R.rank X = weight t T ⊤ := by
  have := R.rk_eq_zero.mp p.rank_zero
  exact (p.deg hv).trans ((t.length.sb_top _).trans
    (t.length_high (slopeGE_torsion ..))).symm

theorem short (hv : v.weight = 1) (h : Safe v T) (b : Kin v W B.form)
    {j} (e : B.map (B.twist v k) j = δ) : ShortExactA j (O.q (B.twist v k)) := by
  have r := p.rank_zero
  have d := p.deg hv
  obtain ⟨A,a,i,m,s⟩ := p
  have kill := O.acts h a (a.twist k) (z := 0) m (by rw [s.2.seq_eq_zero,Mor.seq_zero])
  refine ses ?_ ((kill b (b.twist k) j e).trans (Mor.seq_zero ..))
    (O.epic h (a.twist k) s.3 (b.twist k)) ?_ ?_
  · apply (B.mono_iff ..).mp
    rw [e,←m,A.mono_iff]
    exact s.1
  · rw [r,add_zero,←rk,←rk]
  · rw [shift B hv,d]

end Dry
end Orbit
end OAI.NumberTheory.Langlands.LatticeModifications.Lifting

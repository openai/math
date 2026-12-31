module

public import OAI.NumberTheory.Langlands.RowCore
public import OAI.NumberTheory.Langlands.Row.Limit.RowLimit
public import OAI.NumberTheory.Langlands.SG.SGMirror

/-!
# Limit of register functors

Given a source groupoid (fixed or mirrored), register functors
into row groupoids in a family, and a full row limit, we get a
register functor on the row limit.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Row.Limit

open Filter
open scoped SG

variable {I : Type} {u : Ultrafilter I} {Gs : I → SG} {G : SG} {C : I → Ac} {D : Ac}
    [∀ i, Tensor (C i)] [∀ i, Rows (C i)] [Tensor D] [Rows D]
    (R : Limit u C D) (M : SG.Mirror u Gs G) (Fs : ∀ i, SGFun (Gs i) (Row.core (C i)))

structure RegLimit (F : SGFun G (Row.core D)) : Prop where
  dim (x) : (F.row x).dim = 1
  rep {x} (a : M.S.Cursor x) : R.Rep (fun i => (Fs i).row (a.val i)) (F.row x)
  iso {x y} (a : M.S.Cursor x) (b : M.S.Cursor y) (f : GA x y) :
    ∀ᶠ i in u, ∀ g, M.Mark a b f i g → R.Mark (F.iso f) i ((Fs i).iso g)
  mul {x y} (a : M.S.Cursor x) (b : M.S.Cursor y) :
    ∀ᶠ i in u, R.Mark (F.mulIso x y) i ((Fs i).mulIso (a.val i) (b.val i))
  unit : ∀ᶠ i in u, R.Mark F.unitIso i (Fs i).unitIso

namespace Factory


/-! An auxiliary tracing API for checking identities. Use a context
`σ` inhabited a.e. (for example, actual marked representatives of input
arrows). Thus can give representatives at intermediate steps as
total functions of the context, even when undefined on a small set. -/

structure CR (A : Row D) where
  val : ∀ i, Row (C i)
  rep : R.Rep val A

abbrev one : CR R 1 := ⟨_, R.rep_one⟩

section
variable {R} {A B X Y : Row D}
  (a : CR R A) (b : CR R B) (x : CR R X) (σ : I → Type*)

abbrev CR.mul : CR R (A * B) := ⟨_, R.rep_mul a.rep b.rep⟩

abbrev CR.Arr := ∀ i, σ i → Iso (a.val i) (b.val i)

def Good (f : A.Iso B) (fs : a.Arr b σ) : Prop :=
  ∀ᶠ i in u, ∀ s, R.Mark f i (fs i s)

lemma refl : Good a a σ (.refl A) (fun _ _ => .refl _) :=
  (R.mark_refl a.rep).mono fun _ h _ => h

lemma assoc : Good ((a.mul b).mul x) (a.mul (b.mul x)) σ
    (.mulAssoc A B X) (fun i _ => .mulAssoc (a.val i) (b.val i) (x.val i)) :=
  (R.mark_mulAssoc a.rep b.rep x.rep).mono fun _ h _ => h

lemma braid : Good (a.mul b) (b.mul a) σ
    (.mulComm A B) (fun i _ => .mulComm (a.val i) (b.val i)) :=
  (R.mark_mulComm a.rep b.rep).mono fun _ h _ => h

lemma lUnit : Good ((one R).mul a) a σ (.oneMul A) (fun i _ => .oneMul (a.val i)) :=
  (R.mark_oneMul a.rep).mono fun _ h _ => h

lemma rUnit : Good (a.mul (one R)) a σ (.mulOne A) (fun i _ => .mulOne (a.val i)) :=
  (R.mark_mulOne a.rep).mono fun _ h _ => h

variable {a b x σ} {y : CR R Y} {f : A.Iso B} {fs : a.Arr b σ}

lemma Good.seq {g : B.Iso X} {gs} (hf : Good a b σ f fs) (hg : Good b x σ g gs) :
    Good a x σ (f.trans g) (fun i s => (fs i s).trans (gs i s)) := by
  filter_upwards [hf, hg, R.mark_trans a.rep b.rep x.rep f g] with i hi hj h s
  exact h _ (hi s) _ (hj s)

lemma Good.tensor {g : X.Iso Y} {gs} (hf : Good a b σ f fs) (hg : Good x y σ g gs) :
    Good (a.mul x) (b.mul y) σ (f.mul g) (fun i s => (fs i s).mul (gs i s)) := by
  filter_upwards [hf, hg, R.mark_mul a.rep x.rep b.rep y.rep f g] with i hi hj h s
  exact h _ (hi s) _ (hj s)

lemma agree (H : R.Full) (hs : ∀ᶠ i in u, Nonempty (σ i))
    {g : A.Iso B} {gs} (hf : Good a b σ f fs) (hg : Good a b σ g gs)
    (h : ∀ i s, fs i s = gs i s) : f = g := by
  apply H.iso_ext a.rep b.rep
  filter_upwards [hf, hg, hs] with i hi hj ⟨s⟩
  exact ⟨_, hi s, (h i s).symm ▸ hj s⟩

end

/-! Candidate data via fullness. -/

structure Kit where
  obj : G → Row D
  dim (x) : (obj x).dim = 1
  rep {x} (a : M.S.Cursor x) : R.Rep (fun i => (Fs i).row (a.val i)) (obj x)
  map {x y} : GA x y → Iso (obj x) (obj y)
  mul (x y : G) : Iso (obj x * obj y) (obj (x ⋄₉ y))
  unit : Iso 1 (obj G.one)
  map_spec {x y} (a : M.S.Cursor x) (b : M.S.Cursor y) (f : GA x y) :
    ∀ᶠ i in u, ∀ g, M.Mark a b f i g → R.Mark (map f) i ((Fs i).iso g)
  mul_spec {x y} (a : M.S.Cursor x) (b : M.S.Cursor y) :
    ∀ᶠ i in u, R.Mark (mul x y) i ((Fs i).mulIso (a.val i) (b.val i))
  unit_spec : ∀ᶠ i in u, R.Mark unit i (Fs i).unitIso

theorem kit (H : R.Full) : Nonempty (Kit R M Fs) := by
  let c := M.S.base
  choose F hr hd using fun x =>
    H.row_of (fun i => (Fs i).row ((c x).val i)) 1 zero_lt_one
  have hrep {x} (a : M.S.Cursor x) :
      R.Rep (fun i => (Fs i).row (a.val i)) (F x) := by rw [a.eq_base]; exact hr x
  have map (x y) (f : GA x y) :
      ∃ m : Iso (F x) (F y), ∀ᶠ i in u, ∀ g, M.Mark (c x) (c y) f i g →
        R.Mark m i ((Fs i).iso g) := by
    have e := M.live (c x) (c y) f
    obtain ⟨m, hm⟩ := H.iso_of (hr x) (hr y) (by simp [hd])
      (fun i k => ∃ g, M.Mark (c x) (c y) f i g ∧ k = (Fs i).iso g) (by
        filter_upwards [e] with i hi
        obtain ⟨g, hg⟩ := hi.exists
        exact ⟨_, g, hg, rfl⟩)
    refine ⟨m, ?_⟩
    filter_upwards [e, hm] with i hi ⟨_, ⟨g', hg', rfl⟩, hk⟩ g hg
    rwa [hi.unique hg hg']
  choose m hm using map
  choose l hl using fun x y => H.iso_of_strict (R.rep_mul (hr x) (hr y))
    (hrep ((c x).prod (c y))) (by simp [hd]) (fun i => (Fs i).mulIso _ _)
  obtain ⟨o, ho⟩ := H.iso_of_strict R.rep_one (hrep M.S.empty) (by simp [hd])
    (fun i => (Fs i).unitIso)
  refine ⟨⟨F, hd, hrep, m _ _, l, o, ?_, ?_, ho⟩⟩
  · intro x y a b f
    rw [a.eq_base, b.eq_base]; exact hm x y f
  · intro x y a b
    rw [a.eq_base, b.eq_base]; exact hl x y

namespace Kit
variable {R M Fs} (H : R.Full) (p : Kit R M Fs)
variable {x y z w : G}

abbrev onObj (a : M.S.Cursor x) : CR R (p.obj x) := ⟨_, p.rep a⟩

section
variable (σ : I → Type*)

lemma map_good (a : M.S.Cursor x) (b : M.S.Cursor y) (f : GA x y)
    (fs : ∀ i, σ i → GA (a.val i) (b.val i)) (h : ∀ᶠ i in u, ∀ s, M.Mark a b f i (fs i s)) :
    Good (p.onObj a) (p.onObj b) σ (p.map f) (fun i s => (Fs i).iso (fs i s)) := by
  filter_upwards [p.map_spec a b f, h] with i hi hi' s using hi _ (hi' s)

lemma mul_good (a : M.S.Cursor x) (b : M.S.Cursor y) :
    Good ((p.onObj a).mul (p.onObj b)) (p.onObj (a.prod b)) σ
      (p.mul x y) (fun i _ => (Fs i).mulIso (a.val i) (b.val i)) :=
  (p.mul_spec a b).mono fun _ hi _ => hi

lemma unit_good :
    Good (one R) (p.onObj M.S.empty) σ p.unit (fun i _ => (Fs i).unitIso) :=
  p.unit_spec.mono fun _ hi _ => hi

end

/-! Functor identities, by tracing. Context Unit for constraints.
For binary identities, context a pair of marked representatives of
input arrows. -/

include H

lemma id (a : M.S.Cursor x) : p.map (.id x) = .refl _ :=
  agree H (Eventually.of_forall fun _ => ⟨()⟩)
    (p.map_good (fun _ => Unit) a a _ (fun _ _ => .id _) ((M.id a).mono fun _ hi _ => hi))
    (refl _ _) (fun i _ => (Fs i).iso_id _)

lemma seq (a : M.S.Cursor x) (b : M.S.Cursor y) (c : M.S.Cursor z)
    (f : GA x y) (g : GA y z) : p.map (f ≫₉ g) = (p.map f).trans (p.map g) := by
  let σ i := {h // M.Mark a b f i h} × {k // M.Mark b c g i k}
  have hs : ∀ᶠ i in u, Nonempty (σ i) := by
    filter_upwards [M.live a b f, M.live b c g] with i hi hj
    obtain ⟨h, hh⟩ := hi.exists
    obtain ⟨k, hk⟩ := hj.exists
    exact ⟨⟨⟨h, hh⟩, ⟨k, hk⟩⟩⟩
  have hf := p.map_good σ a b f (fun _ s => s.1.val) (.of_forall fun _ s => s.1.property)
  have hg := p.map_good σ b c g (fun _ s => s.2.val) (.of_forall fun _ s => s.2.property)
  have h := p.map_good σ a c (f ≫₉ g) (fun _ s => s.1.val ≫₉ s.2.val)
    ((M.seq a b c f g).mono fun _ hi s => hi _ s.1.property _ s.2.property)
  exact agree H hs h (hf.seq hg) (fun i _ => (Fs i).iso_seq _ _)

lemma mul_nat (a : M.S.Cursor x) (b : M.S.Cursor y) (c : M.S.Cursor z) (d : M.S.Cursor w)
    (f : GA x y) (g : GA z w) :
    ((p.map f).mul (p.map g)).trans (p.mul y w) =
      (p.mul x z).trans (p.map (f ⊗₉ g)) := by
  let σ i := {h // M.Mark a b f i h} × {k // M.Mark c d g i k}
  have hs : ∀ᶠ i in u, Nonempty (σ i) := by
    filter_upwards [M.live a b f, M.live c d g] with i hi hj
    obtain ⟨h, hh⟩ := hi.exists
    obtain ⟨k, hk⟩ := hj.exists
    exact ⟨⟨⟨h, hh⟩, ⟨k, hk⟩⟩⟩
  have hf := p.map_good σ a b f (fun _ s => s.1.val) (.of_forall fun _ s => s.1.property)
  have hg := p.map_good σ c d g (fun _ s => s.2.val) (.of_forall fun _ s => s.2.property)
  have h := p.map_good σ (a.prod c) (b.prod d) (f ⊗₉ g) (fun _ s => s.1.val ⊗₉ s.2.val)
    ((M.tensor a b c d f g).mono fun _ hi s => hi _ s.1.property _ s.2.property)
  exact agree H hs
    ((hf.tensor hg).seq (p.mul_good σ b d))
    ((p.mul_good σ a c).seq h)
    (fun i _ => (Fs i).mulIso_nat _ _)

end Kit
end Factory

open Factory

variable {R}

theorem Full.regLimit (H : R.Full) : ∃ F, R.RegLimit M Fs F := by
  obtain ⟨p⟩ := kit R M Fs H
  let σ := fun _ : I => Unit
  have hs : ∀ᶠ i in u, Nonempty (σ i) := .of_forall fun _ => ⟨()⟩
  let C₀ := M.S.base
  refine ⟨{
    obj := p.obj
    map := p.map
    mul := p.mul
    unit := p.unit
    map_id x := p.id H (C₀ x)
    map_seq := p.seq H (C₀ _) (C₀ _) (C₀ _)
    mul_nat := p.mul_nat H (C₀ _) (C₀ _) (C₀ _) (C₀ _)
    assoc := ?_
    braid := ?_
    lunit := ?_
    runit := ?_
  }, p.dim, p.rep, p.map_spec, p.mul_spec, p.unit_spec⟩
  · intro x y z
    let a := C₀ x
    let b := C₀ y
    let c := C₀ z
    have h := p.map_good σ ((a.prod b).prod c) (a.prod (b.prod c)) (.assoc x y z)
      (fun i _ => .assoc (a.val i) (b.val i) (c.val i))
      ((M.assoc a b c).mono fun _ hi _ => hi)
    exact agree H hs
      (((p.mul_good σ a b).tensor (refl (p.onObj c) σ)).seq
        ((p.mul_good σ (a.prod b) c).seq h))
      ((assoc (p.onObj a) (p.onObj b) (p.onObj c) σ).seq
        (((refl _ _).tensor (p.mul_good σ b c)).seq (p.mul_good σ a (b.prod c))))
      (fun i _ => (Fs i).assoc (a.val i) (b.val i) (c.val i))
  · intro x y
    let a := C₀ x
    let b := C₀ y
    have h := p.map_good σ (a.prod b) (b.prod a) (.braid x y)
      (fun i _ => .braid (a.val i) (b.val i)) ((M.braid a b).mono fun _ hi _ => hi)
    exact agree H hs
      ((p.mul_good σ a b).seq h)
      ((braid (p.onObj a) (p.onObj b) σ).seq (p.mul_good σ b a))
      (fun i _ => (Fs i).braid (a.val i) (b.val i))
  · intro x
    let a := C₀ x
    have h := p.map_good σ (M.S.empty.prod a) a (.lUnit x)
      (fun i _ => .lUnit (a.val i)) ((M.lUnit a).mono fun _ hi _ => hi)
    exact agree H hs
      (((p.unit_good σ).tensor (refl (p.onObj a) σ)).seq
        ((p.mul_good σ M.S.empty a).seq h))
      (lUnit (p.onObj a) σ)
      (fun i _ => (Fs i).lunit (a.val i))
  · intro x
    let a := C₀ x
    have h := p.map_good σ (a.prod M.S.empty) a (.rUnit x)
      (fun i _ => .rUnit (a.val i)) ((M.rUnit a).mono fun _ hi _ => hi)
    exact agree H hs
      (((refl (p.onObj a) σ).tensor (p.unit_good σ)).seq
        ((p.mul_good σ a M.S.empty).seq h))
      (rUnit (p.onObj a) σ)
      (fun i _ => (Fs i).runit (a.val i))

section Fixed
variable (R) (Fs : ∀ i, SGFun G (Row.core (C i)))

abbrev RegFixed := R.RegLimit (SG.Mirror.fixed u G) Fs

variable {R}

theorem Full.regFixed (H : R.Full) : ∃ F, R.RegFixed Fs F := H.regLimit _ Fs

variable {Fs} {F : SGFun G (Row.core D)}

namespace RegFixed

variable (h : R.RegFixed Fs F)
include h

lemma row (x : G) : R.Rep (fun i => (Fs i).row x) (F.row x) :=
  h.rep ((SG.fixedShape I G).base x)

lemma mulIso (x y : G) :
    ∀ᶠ i in u, R.Mark (F.mulIso x y) i ((Fs i).mulIso x y) :=
  h.mul ((SG.fixedShape I G).base x) ((SG.fixedShape I G).base y)

lemma iso_map {x y : G} (f : GA x y) :
    ∀ᶠ i in u, R.Mark (F.iso f) i ((Fs i).iso f) :=
  (h.iso ((SG.fixedShape I G).base x) ((SG.fixedShape I G).base y) f).mono fun _ hi =>
    hi f rfl

end RegFixed
end Fixed
end OAI.NumberTheory.Langlands.Row.Limit

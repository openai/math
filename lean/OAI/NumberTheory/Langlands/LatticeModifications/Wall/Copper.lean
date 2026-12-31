module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Exchange
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Darning.Needle
public import OAI.NumberTheory.Langlands.LatticeModifications.Fax
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Tag
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Setting
public import OAI.NumberTheory.Langlands.LatticeModifications.ClassicalPilot
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Full
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Camera
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Point
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TuneNear
import OAI.NumberTheory.Langlands.Fpqc
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Divest
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.LiftNear

/-!
# Reading through a Darning

Add the finite camera for a side to a test chart. Pay the loss in
the full-matrix lift out of the inspection constant. For a Darning
this yields a single-atom thread with a receipt given by the sig/pay
of an honest full lift of an arc, close through the requested depth.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space

variable {R : Roster} {S S' : Shape R} {O : Layer S} {X : Farm O} {ℓ : ℕ}
  {F : FieldOver R.toGround}

namespace Inspection

variable (q : Inspection X.space) (eye : q.space ⟶ S'.atlas ℓ)

def lens : Spool.Gauge X where
  cost := (R.p : ℝ)^ℓ
  bound := one_le_pow₀ (Nat.one_le_cast.mpr (Nat.Prime.one_lt Fact.out).le)
  q := {
    q with
    ι := q.ι ⊕ S'.camera ℓ
    finite := by have := q.finite; infer_instance
    coord i _ x := Sum.elim (q.coord · x) (S'.pixel · (eye.app x)) i
    map := by
      rintro (i|i) A B f x
      · exact q.map i f x
      · change f (S'.pixel ..) = S'.pixel _ (eye.app _)
        rw [eye.naturality,S'.pixel_map] }

variable {q} {eye} {r : ℝ} {hr : 0 < r}

lemma Near.norm {a b : q.space F.ring} {d} (h : q.Near (F.valEnv hr) d a b) (i) :
    ‖q.coord i b - q.coord i a‖ ≤ Real.exp (-(r*d)) := by
  rcases eq_or_ne (q.coord i a) (q.coord i b) with e | e
  · rw [e,sub_self,norm_zero]
    exact (Real.exp_pos _).le
  have hh : d ≤ -Real.log ‖q.coord i b - q.coord i a‖ / r := (h.1 i).resolve_left e
  rw [← Real.log_le_iff_le_exp (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm e)))]
  rw [le_div_iff₀ hr,mul_comm] at hh
  simpa only [neg_neg] using neg_le_neg hh

lemma Near.lens {a b : q.space F.ring} {d} (hd : 0 < d)
    (h : (q.lens eye).q.Near (F.valEnv hr) ((q.lens eye).cost * d) a b)
    (x : S'.atlas ⊤ F.ring) (hx : (S'.forget le_top).app x = eye.app a) :
    q.Near (F.valEnv hr) d a b ∧
      ∃ y : S'.atlas ⊤ F.ring, (S'.forget le_top).app y = eye.app b ∧
        Shape.Matrices.Near F.osc (.const (r*d)) (S'.full x) (S'.full y) := by
  have hk : (0 : ℝ) < R.p ^ ℓ := one_pos.trans_le (q.lens eye).bound
  constructor
  · have hd' := le_mul_of_one_le_left hd.le (q.lens eye).bound
    exact ⟨fun i => (h.1 (.inl i)).imp_right hd'.trans, h.2⟩
  · rw [show r*d = r*(R.p^ℓ * d) / R.p^ℓ by
      rw [eq_div_iff hk.ne', mul_assoc, mul_comm d]]
    refine Shape.lift_near F.osc (mul_pos hr (mul_pos hk hd)) (fun i => ?_)
    rw [hx]
    exact h.norm (.inr i)

end Inspection

namespace Darning

variable {n : Darning X S' ℓ} {H : (S'.Panel → ℝ) → EPicR X.special.gd}
  {β : Type} [PartialOrder β] {v : Vein (S'.gd ℓ) β}

lemma Valid.thread (hn : n.Valid H) (hv : v.Valid) (l : EPicR X.special.gd)
    (hl : EPicR.pull (X.special.gd.restrictMap n.src) l = EPicR.pull n.gd v.horiz) :
    ∃ t : Spool.Thread X β, t.vein.horiz = l ∧
      Set.range t.vein.sig ⊆ Set.range v.sig ∧
      ∀ {F : FieldOver R.toGround} {r} (hr : 0 < r)
        (x : X.space F.ring) (y : S'.atlas ⊤ F.ring),
        n.Through x y → ∀ hx hx',
          t.offers ⟨F.valEnv hr,x,hx,hx'⟩
            (fun b w d => ∃ y' : S'.atlas ⊤ F.ring,
              Shape.Matrices.Near F.osc (.const (r*d)) (S'.full y) (S'.full y') ∧
              b = v.sig (point ((S'.forget le_top).app y') ⊥) ∧
              w = v.pay (F.valEnv hr) ((S'.forget le_top).app y')) := by
  obtain ⟨u,hu,huh,hs,hp⟩ := (hv.pull n.gd).descend
    (X.special.gd.ff_restrict _) hn.surj l hl
  let q : Inspection X.space := ⟨n.sheet,n.over,hn.charted,Empty,inferInstance,
    Empty.elim, by rintro ⟨⟩⟩
  refine ⟨⟨u,hu,q.lens n.right⟩,huh,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    obtain ⟨y,rfl⟩ := hn.surj.fpqc.pt x
    exact ⟨ptMap n.tgt y,(hs y).symm⟩
  · rintro K r hr x y ⟨a,ha,hy⟩ hx hx'
    refine ⟨a,ha,?_⟩
    intro d hd b hb j hj
    obtain ⟨y',e,hnear⟩ := (Inspection.Near.lens (hr := hr) (q := q) hd hb y hy.symm).2
    have : IsLocalRing K.ring := inferInstanceAs (IsLocalRing (K.valEnv hr).R)
    obtain ⟨p,rfl,hpy⟩ := hn.lift (A := K.ring) j b hj.symm
    refine ⟨y',hnear,?_⟩
    constructor
    · rw [e,← hpy]; exact hs (point p ⊥)
    · exact ((hp (K.valEnv hr) p).trans (hv.pay_pull ..)).trans
        (congrArg (v.pay _) (hpy.trans e.symm))

end Darning
end OAI.NumberTheory.Langlands.LatticeModifications.Wall

/-!
## From a desk tag to a physical receipt via a Darning

Unnormalize the arc price against actual valuations. Use full-lift
proximity and Harness to meet the Facsimile test through
the inspection depth, truncated only by the agreement on the tag
itself.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open FieldSetup _root_.OAI.NumberTheory.Langlands.Witt Profile BankSpec Hasse AG Space

section

variable {R : Ground} (K : FieldOver R) {r : ℝ}

/-- Raw (physical valuations) environment. -/
def FieldOver.rawEnv : ValEnv R.k :=
 { K.valEnv one_pos with
    val := (fun x : K.K => -Real.log ‖x‖)
    val_mul hx hy := by simpa only [FieldOver.valEnv,div_one] using
      (K.valEnv one_pos).val_mul hx hy
    mem hx := by simpa only [FieldOver.valEnv,div_one] using (K.valEnv one_pos).mem hx }

variable {X : Space R.k} {G : GD X}

lemma Notch.rawEnv (hr : 0 < r) (n : Notch G) (x : X K.ring) :
    n.price K.rawEnv x = r * n.price (K.valEnv hr) x := by
  let e : n.line.val.Frame x := Classical.choice (QC.Line.Frame.nonempty _ _)
  erw [n.price_eq _ _ e, n.price_eq _ _ e]
  change n.rate * K.rawEnv.val _ = r * (n.rate * (K.rawEnv.val _ / r))
  rw [mul_left_comm, mul_div_cancel₀ _ hr.ne']
  rfl

lemma Vein.Valid.rawEnv (hr : 0 < r) {β : Type*} [PartialOrder β]
    {v : Vein G β} (h : v.Valid) (x : X K.ring) :
    v.pay K.rawEnv x = r * v.pay (K.valEnv hr) x := by
  let y : (X.red (v.lower (v.sig (point x ⊥)))).space K.ring :=
    ⟨x,h.mem K.rawEnv _ rfl⟩
  have hb := Set.mem_range_self (f := v.sig) (point x ⊥)
  rw [v.pay_eq K.rawEnv x _ hb y rfl rfl, v.pay_eq (K.valEnv hr) x _ hb y rfl rfl]
  exact Notch.rawEnv K hr _ y

end

variable {F : Type} [Field F] [NumberField F] {K : FieldSetup F}
  {p : Nat.Primes} {l : K.Scope p} {I : Type} [Fintype I] [DecidableEq I]
  {S : Shape (l.roster I)} {i : I} {a : Option (S.profile i).Aux}
  {C : Scene S l.field}

lemma Scene.Framed.sound_near {x : C.Framed} {t : ℝ} {y : S.atlas ⊤ l.field.ring}
    (ht : 0 ≤ t)
    (htg : ∀ j, (C.tag j).α - p.val ∈ Tags.integralDepth p _ t)
    (hy : Shape.Matrices.Near (S := S) l.field.osc (.const t) (S.full x.pilot.data) (S.full y))
    (d : (S.profile i).Desk a) :
    Tags.Framed.Sound (p := p) (x i) t (S.detail i y) d := by
  apply Tags.Framed.sound_of_uniform ht
  · rw [x.pilot_full] at hy
    have h := (hy.box i).map (I := l.field.osc.depth)
      (algebraMap l.field.osc.W l.field.osc.Frame) (fun _ => le_rfl)
    exact VertexData.ext h.before h.last
  · intro j
    have e := htg ⟨i,j⟩
    rw [← Tags.comap_depth, Ideal.mem_comap, map_sub, map_natCast] at e
    exact e

/-- Physical receipt format, with a choice of shelf. -/
def Tender {s : BankSpec} {n b : ℕ} (f : s.shelf (Fin n)) (D : ℕ) (t : ℝ)
    (x : s.Bank (FrameC p)) (σ : Sig b n) (cost : ℝ) : Prop :=
  ∃ Z : s.Bank (AinfQ p (Cp p)), Facsimile D t x (s.includeFrame Z) ∧
    let w := f.pair D Z
    w.Margin b ∧ ∃ z : w.Price σ (fun a => - Real.log ‖a‖), z.budget.normal = cost

variable {n b D : ℕ} {f : ((S.profile i).spec a).shelf (Fin n)}
  {d : (S.profile i).Desk a} {ℓ : ℕ}
  {v : Vein (S.gd ℓ) (Sig b n)}

lemma Shape.DeskTag.tender (h : S.DeskTag i D d f v)
    (hD : (l.perm : Equiv.Perm K.Emb)^D = 1)
    {r} (hr : 0 < r) {x : C.Framed} {t} {y : S.atlas ⊤ l.field.ring}
    (ht : 0 ≤ t) (htg : ∀ j, (C.tag j).α - p.val ∈ Tags.integralDepth p _ t)
    (hy : Shape.Matrices.Near (S := S) l.field.osc (.const t) (S.full x.pilot.data) (S.full y)) :
    Tender (p := p) f D t ((x i).bank d)
      (v.sig (point ((S.forget le_top).app y) ⊥))
      (r * v.pay (l.field.valEnv hr) ((S.forget le_top).app y)) := by
  refine ⟨S.voucher i D d y,
    (Scene.Framed.sound_near ht htg hy d).facsimile rfl ht hD,
    h.margin y,?_⟩
  erw [← h.valid.rawEnv]
  have : PerfectRing l.field.rawEnv.R (l.roster I).p :=
    inferInstanceAs (PerfectRing l.field.ring (l.roster I).p)
  have : PerfectRing l.field.rawEnv.K (l.roster I).p :=
    inferInstanceAs (PerfectRing l.field.K (l.roster I).p)
  exact h.price l.field.rawEnv y

lemma Spool.Thread.offers_mono {R : Roster} {S : Shape R} {O : Layer S} {X : Farm O}
    {β : Type} [PartialOrder β] {t : Spool.Thread X β} {z t₀ t₁}
    (h : t.offers z t₀) (ht : ∀ y f d, 0 < d → t₀ y f d → t₁ y f d) :
    t.offers z t₁ :=
  Gauge.sells.mono h (fun _ => ht _ _)

/-- One thread for a standard desk on one sheet. -/
lemma Darning.Valid.sell {S' : Shape (l.roster I)} {O : Layer S'} {X : Farm O}
    {n₀ : Darning X S ℓ} {H : (S.Panel → ℝ) → EPicR X.special.gd}
    (hn : n₀.Valid H) (hv : S.DeskTag i D d f v)
    (hD : (l.perm : Equiv.Perm K.Emb)^D = 1)
    (w : S.Panel → ℝ) (hw : S.widthPrice w = S.deskClass i d) :
    ∃ t : Spool.Thread X (Sig b n), t.vein.horiz = H w ∧
      Set.range t.vein.sig ⊆ Set.range v.sig ∧
      ∀ (C : Scene S l.field) (y : C.Framed) {r} (hr : 0 < r)
        (x : X.space l.field.ring), n₀.Through x y.pilot.data → ∀ hx hx',
          t.offers ⟨l.field.valEnv hr,x,hx,hx'⟩
            (fun σ money u => ∀ v ∈ Set.Icc 0 (r*u),
              (∀ j, (C.tag j).α - p.val ∈ Tags.integralDepth p _ v) →
              Tender (p := p) f D v ((y i).bank d) σ (r * money)) := by
  obtain ⟨t,ht,hs,h⟩ := hn.thread hv.valid (H w) (by rw [hn.horizon,hv.horiz,hw])
  refine ⟨t,ht,hs,fun C y _ hr x hx _ _ =>
    Spool.Thread.offers_mono (h hr x _ hx _ _) ?_⟩
  rintro _ _ u _ ⟨z,hz,rfl,rfl⟩ v ⟨h₀,h₁⟩ htg
  exact hv.tender hD hr h₀ htg (hz.mono (fun _ _ => h₁))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall

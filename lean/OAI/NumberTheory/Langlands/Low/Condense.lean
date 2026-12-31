module

public import OAI.NumberTheory.Langlands.Low.VatTail.Tail
public import OAI.NumberTheory.Langlands.Wires.Restrict
import OAI.NumberTheory.Langlands.Low.Basin.Steep
import OAI.NumberTheory.Langlands.Wires.Extension
import OAI.NumberTheory.Langlands.AF.AFGraph
import OAI.NumberTheory.Langlands.WireSys.Emb.Factor
import OAI.NumberTheory.Langlands.Length.SbDist
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Restriction of a through amplifier to chart images
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Low

open scoped Ac

namespace Basin

open CategoryTheory.Langlands

namespace Condense

section
variable {N : Ac.{0}} [Tensor N]

/-- Restrict tensors to cylinder-closed subsystems. -/
theorem restrict {P Q : RawPP N} (T : TensorPP Q) (f : P.Hom Q) (hf : f.Injective)
    (h : ∀ Y {X} (p : P.pred X), ∃ q, f q = T.cyl Y (f p)) :
    ∃ R : TensorPP P, R.Compat T f := by
  have (Y : N) : ∃ c : P.Hom (P.pull (tRight Y)), ∀ {X} (p : P.pred X),
      f (c p) = T.cyl Y (f p) := by
    let a := (T.cylHom Y).comp f
    let b := f.pull (tRight Y)
    have le : a.range ≤ b.range := by
      rintro X _ ⟨p, rfl⟩
      exact h Y p
    have hb : b.Injective := fun _ _ _ h => hf h
    exact ⟨a.liftThrough b hb le, fun p => a.app_liftThrough b hb le p⟩
  choose c hc using this
  let r Y {X} (p : P.pred X) : P.pred (X ⊗ₒ Y) := c Y p
  have eq Y {X} (p : P.pred X) : f (r Y p) = T.cyl Y (f p) := hc Y p
  let R : TensorPP P :=
    { cyl := r
      cyl_top Y := (c Y).app_top
      cyl_bot Y := (c Y).app_bot
      cyl_inf Y := (c Y).app_inf
      cyl_sup Y := (c Y).app_sup
      cyl_map Y := (c Y).app_map
      cyl_pre Y := (c Y).app_pre
      cyl_nat g p := by
        apply hf.le_iff.mp
        rw [f.app_map, eq, eq]
        exact T.cyl_nat ..
      cyl_assoc p Y Z := by
        apply hf
        rw [f.app_map, eq, eq, eq, T.cyl_assoc]
      cyl_unit p := by
        apply hf
        rw [f.app_map, eq, T.cyl_unit] }
  exact ⟨R, eq⟩

/-- Restrict an amplifier to its image. -/
theorem shrink {S : Store} {B : ChartBook S} {K : PackOn B N} {P Q R : WireSys N}
    (A : P.Amplifier K R) (e : Q.Emb R)
    (h : ∀ i {X} (p : P.pred (K.bat i ⊗ₒ X)), ∃ q, e q = A.close i p) :
    ∃ L : P.Amplifier K Q,
      ∀ i {X} (p : P.pred (K.bat i ⊗ₒ X)), e (L.close i p) = A.close i p := by
  have hid i : (A.hide i).range ≤ e.range := by
    rintro X _ ⟨p, rfl⟩
    exact h i p
  have base : A.base.range ≤ e.range := by
    rintro X _ ⟨p, rfl⟩
    rw [← A.close_lcyl B.empty]
    exact h _ _
  let L : P.Amplifier K Q :=
    { small := A.small
      base := A.base.liftThrough e base
      hide i := (A.hide i).liftThrough e (hid i)
      hide_install s _ p := e.injective (by simp)
      hide_lcyl i _ p := e.injective (by simp) }
  exact ⟨L, fun i _ p => (A.hide i).app_liftThrough e (hid i) p⟩

end

variable {N C : Ac.{0}} [Tensor N]
  [Abel C] [TauDepth C] [Measured C] [LocalCore C] [SemTensor C] [TailTensor C]
  [Subsingleton (Eval C)]
variable {S : Store.{0}} {B : ChartBook S}
variable {F : TFun N (FB C)} {K : PackOn B N}
variable {X Y : N} {d c : ℝ}

variable {M : Basin F K} (G : M.union.Placement (rank F))

def wire (d : ℝ) : (G.wires.eval d).pp.Hom (M.W.eval d).pp.toRawPP :=
  (G.extn.pp d).toHom

def sub (p : Sb (G.wires.eval d X)) : Sb (M.W.eval d X) := G.extn.sub p

theorem mem (p : Sb (G.wires.eval d X)) : M.Mem (sub G p) :=
  (G.sub_iff (X := X) _).mpr ⟨p, rfl⟩

variable [Wires.ExtensionKit.{0,0}]

theorem len_sub (p : Sb (G.wires.eval d X)) :
    (len M.D).sb (sub G p) = (len G.D).sb p :=
  (G.extn.sb_sub G.scales p).trans (mul_one _)

theorem inj : Function.Injective (sub (d := d) (X := X) G) :=
  G.extn.sub_injective G.scales one_ne_zero

theorem ten (hd : 0 < d) :
    ∃ R : TensorPP (G.wires.eval d).pp.toRawPP,
      R.Compat (M.ten hd) (wire G d) :=
  restrict _ _ (fun _ => inj G) fun Y _ p =>
    (G.sub_iff _).mp (M.mem_cyl hd (mem G p) Y)

variable (z : G.Scalars)

@[instance_reducible] def pot : Pot F where
  D := G.D
  tauDepth := z.tauDepth
  raw := G.wires
  ranked := rfl
  ten hd := (ten G hd).choose
  size hd _ s Y := by
    have eq : sub G ((ten G hd).choose.cylSb Y s) = (M.ten hd).cylSb Y (sub G s) :=
      (ten G hd).choose_spec Y s
    rw [← len_sub G, ← len_sub G s, eq]
    exact M.size ..

def emb (hd : 0 < d) : ((pot G z).tap hd).Emb (M.tap hd) where
  toHom := wire G d
  app_cyl := (ten G hd).choose_spec
  rk_app p := congrArg (· / d) (len_sub G p)

theorem amp (hd : 0 < d) :
    ∃ L : (port F hd).sys.Amplifier K ((pot G z).tap hd).sys,
      ∀ i {X} (p : Sb (win d (F (K.bat i ⊗ₒ X)))),
        sub G (L.close i p) = M.close hd i p :=
  shrink (M.amp hd) (emb G z hd)
    (fun i _ p => (G.sub_iff _).mp (M.close_mem hd i p))

@[instance_reducible] def kettle : Kettle F K where
  toPot := pot G z
  amp hd := (amp G z hd).choose

theorem sub_close (hd : 0 < d) (i) (p : Sb (win d (F (K.bat i ⊗ₒ X)))) :
    sub G ((kettle G z).close hd i p) = M.close hd i p :=
  (amp G z hd).choose_spec i p

theorem full (hd : 0 < d) : ((kettle G z).amp hd).Full := by
  intro X q
  obtain ⟨i, p, eq⟩ := M.extract hd (mem G q)
  exact ⟨i, p, inj G ((sub_close G z hd i p).trans eq)⟩

omit [Wires.ExtensionKit] in
theorem push (h : c ≤ d) (p : Sb (G.wires.eval d X)) :
    sub G ((G.wires.down h X).push p) = (M.W.down h X).push (sub G p) := by
  unfold sub
  rw [G.extn.sub_push, G.extn.arr_down]
  rfl

omit [Wires.ExtensionKit] in
theorem pull (h : c ≤ d) (p : Sb (G.wires.eval c X)) :
    sub G ((G.wires.down h X).pull p) = (M.W.down h X).pull (sub G p) := by
  unfold sub
  rw [G.extn.sub_pull, G.extn.arr_down]
  rfl

omit [Wires.ExtensionKit] in
theorem graph (a : Mor (G.wires.eval d X) (G.wires.eval d Y)) :
    sub G ((G.wires.eval d).graphSb a) =
      (M.W.eval d).graphSb (X := X) (Y := Y) (G.extn.arr a) := by
  unfold sub
  rw [AF.graphSb_eq_range, AF.graphSb_eq_range, G.extn.sub_range,
    G.extn.arr_add, G.extn.arr_seq, G.extn.arr_eval, G.extn.arr_eval]
  rfl

@[instance_reducible] def basin : Basin F K where
  toKettle := kettle G z
  close_push hc h i X p := by
    apply inj G
    rw [sub_close]
    refine (M.close_push hc h i p).trans (Eq.symm ?_)
    exact (push G h _).trans (congrArg _ (sub_close G z _ _ _))
  close_pull hc h i X p := by
    apply inj G
    rw [sub_close]
    refine (M.close_pull hc h i p).trans (Eq.symm ?_)
    exact (pull G h _).trans (congrArg _ (sub_close G z _ _ _))
  close_tg hd i s X := by
    apply inj G
    rw [sub_close]
    refine (M.close_tg hd i s X).trans (Eq.symm ?_)
    exact (graph G _).trans (congrArg _ (z.arr_tau s X _))

end Condense

variable {N C : Ac.{0}} [Tensor N]
  [Abel C] [TauDepth C] [Measured C] [LocalCore C] [SemTensor C] [TailTensor C]
  [Subsingleton (Eval C)]
variable {S : Store.{0}} {B : ChartBook S}
variable {F : TFun N (FB C)} {K : PackOn B N}

/-- A rich through environment on the given wires, cuts precisely those
in some chart. -/
public theorem condense [Wires.ExtensionKit.{0,0}] [Wires.RestrictionKit.{0}]
    [DirectedStore S] (M : Basin F K) (a : FromPack F K) :
    ∃ L : Basin F K, L.W.Rich ∧ ∀ {d} (hd : 0 < d), (L.amp hd).Full := by
  obtain ⟨G⟩ := Wires.RestrictionKit.restrict (M.rich_union a) (rank F) (fun _ => rfl)
  obtain ⟨z⟩ := Wires.RestrictionKit.scalars M.central G
  exact ⟨Condense.basin G z, G.rich, fun hd => Condense.full G z hd⟩

variable (L : Basin F K)

theorem dist {d} (hd : 0 < d) i {X}
    (p q : Sb (win d (F (K.bat i ⊗ₒ X)))) :
    (len L.D).sbDist (L.close hd i p) (L.close hd i q) = (len C).sbDist p q := by
  have sup : L.close hd i (p ⊔ q) = _ := (L.hide hd i).app_sup _ _
  have inf : L.close hd i (p ⊓ q) = _ := (L.hide hd i).app_inf _ _
  change _ = L.close hd i p ⊔ L.close hd i q at sup
  change _ = L.close hd i p ⊓ L.close hd i q at inf
  rw [Length.sbDist, Length.sbDist, ← sup, ← inf, L.len_close, L.len_close]

theorem complete [DirectedStore S] [LengthComplete C] [L.W.Rich]
    (h : ∀ {d} (hd : 0 < d), (L.amp hd).Full) :
    LengthComplete L.D := by
  constructor
  intro A s hs
  obtain ⟨d', X, f', ef⟩ := L.W.cover A
  let d := max 1 d'
  have hd : 0 < d := one_pos.trans_le (le_max_left ..)
  let f := L.W.down (le_max_right 1 d') X ≫ₐ f'
  have e : f.Epic := (L.W.down_epic _ _).seq ef
  have hs' (n) : L.Mem (f.pull (s n)) := by
    obtain ⟨i, p, r⟩ := h hd (X := X) (f.pull (s n))
    exact Eq.mp (congrArg _ r) (L.close_mem hd i p)
  obtain ⟨i, hi⟩ := L.common hs'
  choose p hp using fun n => hi n hd
  obtain ⟨q, hq⟩ := LengthComplete.complete _ p (by
    intro ε hε
    obtain ⟨N, hN⟩ := hs ε hε
    refine ⟨N, fun n hn m hm => ?_⟩
    rw [← dist L hd, hp, hp]
    exact ((len _).sbDist_pull ..).trans_lt (hN _ hn _ hm))
  refine ⟨f.push (L.close hd i q), fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hq ε hε
  refine ⟨N, fun n hn => ?_⟩
  rw [← e.push_pull (s n), ← hp]
  exact ((len _).sbDist_push ..).trans_lt ((dist L hd ..).trans_lt (hN _ hn))

public theorem vat [Wires.ExtensionKit.{0,0}] [Wires.RestrictionKit.{0}]
    [DirectedStore S] (M : Basin F K) (a : FromPack F K) :
    Nonempty (Vat F K) := by
  obtain ⟨L, r, h⟩ := M.condense a
  exact ⟨{ toBasin := L, full := h, complete := L.complete h }⟩

end Basin

/-- The rich through-amplifier theorem. -/
public theorem vatAPI [Wires.ExtensionKit.{0,0}] [Wires.RestrictionKit.{0}]
    [Serre.Available.{0}] : VatAPI where
  vat h := by
    obtain ⟨M⟩ := VatTail.ambient h.small
    exact M.vat h

end OAI.NumberTheory.Langlands.Low

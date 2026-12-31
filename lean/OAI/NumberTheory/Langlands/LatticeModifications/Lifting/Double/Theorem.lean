module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Double.System
public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Kronecker.LiftingKronecker
public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.DeformationAPI.DeformAPI
public import OAI.NumberTheory.Langlands.ActionA.Transform
public import OAI.NumberTheory.Langlands.AFExact
public import OAI.NumberTheory.Langlands.LawEnvelope
public import OAI.NumberTheory.Langlands.LawKernel
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.ActionA.Orbit
import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.ModKernel
import OAI.NumberTheory.Langlands.Law.Joint
import OAI.NumberTheory.Langlands.ActionA.InternalBasic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Endpoint doubling by deformation

A differential on kernels and cokernels comes from optimal joining on the
arrow category. The middle inclusion construction bounds its kernel along
finite inclusions by the *remaining* valuation allowance. Thus doubled seeds
still meet the valuation constraint; effacement keeps this iterable.
-/

@[expose] public section

noncomputable section

open scoped OAI.NumberTheory.Langlands.Ac

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Double

open Law ActionA
open Kronecker (src tgt)

variable {A C D E : Ac.{0}} [Tensor A]
variable {S : ActionA C A} {T : ActionA D A} {U : ActionA E A}

abbrev Arr (C : Ac.{0}) := Kronecker.cat C Unit
abbrev edge (p : Arr C) := Kronecker.edge p ()

theorem comm {p q : Arr C} (u : Mor p q) :
    edge p ≫ₐ tgt.map u = src.map u ≫ₐ edge q :=
  Kronecker.comm u ()

def arr {X Y : C} (f : Mor X Y) : Arr C := ⟨X,Y, fun _ => f⟩

abbrev arrAct (S : ActionA C A) : ActionA (Arr C) A := Kronecker.action S

def srcV (F : ModFun S T) : ModFun (arrAct S) T where
  toAF := src.seq F
  move p := F.move (src p)
  natural u a := F.natural (src.map u) a
  assoc p := F.assoc (src p)
  unit p := F.unit (src p)

def tgtV (F : ModFun S T) : ModFun (arrAct S) T where
  toAF := tgt.seq F
  move p := F.move (tgt p)
  natural u a := F.natural (tgt.map u) a
  assoc p := F.assoc (tgt p)
  unit p := F.unit (tgt p)

def edgeV (F : ModFun S T) : ModTrans (srcV F) (tgtV F) where
  app p := F.map (edge p)
  natural u :=
    (F.map_seq ..).symm.trans
      ((congrArg F.map (comm u).symm).trans (F.map_seq ..))
  natural_move p a := F.natural (edge p) (aid a)

variable [Abel D]

structure Rows (F G : ModFun S T) where
  K : ModFun (arrAct S) T
  i : ModTrans K (srcV F)
  mono (p) : (i.app p).Monic
  ker (p) : ExactA (i.app p) (F.map (edge p))
  Q : ModFun (arrAct S) T
  b : ModTrans (tgtV G) Q
  epi (p) : (b.app p).Epic
  coker (p) : ExactA (G.map (edge p)) (b.app p)

namespace Rows

theorem exists_rows (F : ModFun S T) (h : ∀ a, (T.right a).Exact) :
    Nonempty (Rows F F) := by
  obtain ⟨w⟩ := KCRows.exists_rows (edgeV F) h
  exact ⟨⟨_,w.i,w.mono,w.ker,_,w.p,w.epi,w.coker⟩⟩

variable {F G : ModFun S T} (w : Rows F G)

@[instance_reducible] def ι (p : Arr C) : Mor (w.K p) (F (src p)) := w.i.app p
@[instance_reducible] def π (p : Arr C) : Mor (G (tgt p)) (w.Q p) := w.b.app p

theorem ker_nat {p q : Arr C} (u : Mor p q) :
    w.K.map u ≫ₐ w.ι q = w.ι p ≫ₐ F.map (src.map u) := w.i.natural u

theorem coker_nat {p q : Arr C} (u : Mor p q) :
    G.map (tgt.map u) ≫ₐ w.π q = w.π p ≫ₐ w.Q.map u := w.b.natural u

theorem exact_left (p : Arr C) : ExactA (w.ι p) (F.map (edge p)) := w.ker p
theorem exact_right (p : Arr C) : ExactA (G.map (edge p)) (w.π p) := w.coker p
theorem monic (p : Arr C) : (w.ι p).Monic := w.mono p
theorem epic (p : Arr C) : (w.π p).Epic := w.epi p

def post [Abel E] (I J : ModFun T U) (hi : I.toAF.Exact) (hj : J.toAF.Exact) :
    Rows (F.seq I) (G.seq J) where
  K := w.K.seq I
  i := w.i.post I
  mono p := hi.map_monic (w.mono p)
  ker p := (hi.leftExact (w.ker p) (w.mono p)).1
  Q := w.Q.seq J
  b := w.b.post J
  epi p := hj.map_epic (w.epi p)
  coker p := (hj.rightExact (w.coker p) (w.epi p)).1

variable (d : ModTrans w.K w.Q)

def cell (p : Arr C) : Cell (F.map (edge p)) (G.map (edge p)) :=
  ⟨_,w.ι p,w.mono _, w.ker _, _, w.π p,w.epi _, w.coker _, d.app _⟩

theorem cell_nat {p q : Arr C} (u : Mor p q) {P : D}
    {x : Mor P (F (src p))} {y : Mor P (G (tgt p))}
    (h : (w.cell d p).Spec x y) :
    (w.cell d q).Spec (x ≫ₐ F.map (src.map u)) (y ≫ₐ G.map (tgt.map u)) := by
  obtain ⟨k,rfl,hk⟩ := h
  change Mor P (w.K p) at k
  change k ≫ₐ d.app p = y ≫ₐ w.π p at hk
  refine ⟨k ≫ₐ w.K.map u, ?_, ?_⟩
  · change (k ≫ₐ w.K.map u) ≫ₐ w.ι q = (k ≫ₐ w.ι p) ≫ₐ _
    rw [Mor.seq_assoc,w.ker_nat,Mor.seq_assoc]
  · change (k ≫ₐ w.K.map u) ≫ₐ d.app q = _ ≫ₐ w.π q
    rw [Mor.seq_assoc,d.natural,← Mor.seq_assoc,hk,Mor.seq_assoc,← w.coker_nat,Mor.seq_assoc]

def diff : Differential F.toAF G.toAF where
  app f := w.cell d (arr f)
  natural {_ _ _ _ f g u v} h :=
    w.cell_nat d (p := arr f) (q := arr g) (Kronecker.mk u v (fun _ => h))

omit [Abel D] in
private theorem slide {K H : ModFun (arrAct S) T} (t : ModTrans K H)
    (p : Arr C) (a : A) {P : D} (k : Mor P (K p)) :
    (T.map k (aid a) ≫ₐ (K.move p a).hom) ≫ₐ t.app ((arrAct S) p a) =
      T.map (k ≫ₐ t.app p) (aid a) ≫ₐ (H.move p a).hom := by
  rw [Mor.seq_assoc, ← t.natural_move, ← Mor.seq_assoc, ← T.map_seq, Mor.aid_seq]

theorem respects :
    (w.diff d).Respects S T F.isoMove G.isoMove := by
  intro a X Y f P x y h
  obtain ⟨k,rfl,hk⟩ := h
  let p := arr f
  refine ⟨T.map k (aid a) ≫ₐ (w.K.move p a).hom, slide w.i p a k, ?_⟩
  change Mor P (w.K p) at k
  change k ≫ₐ d.app p = y ≫ₐ w.π p at hk
  refine (slide d p a k).trans ?_
  rw [hk]
  exact (slide w.b p a y).symm

end Rows
end OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Double

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Double

open Law ActionA
open Kronecker (src tgt)

variable {A C D E : Ac.{0}} [Tensor A] [Abel A] [Measured A]
variable {S : ActionA C A} {T : ActionA D A} {U : ActionA E A}
variable [Abel D] [Measured D]
variable {σ : System S} {L : TLaw C A} {V : ModFun S T}

namespace Seed

theorem envelope_mono (m : Seed σ L) (e : IsEnvelope L V)
    {X Y} {f : Mor X Y} (h : σ.mono f) : (V.map f).Monic :=
  (len_faithful D).monic_of_rk (by rw [e.rk,m.mono h,e.mass])

theorem envelope_epi (m : Seed σ L) (e : IsEnvelope L V)
    {X Y} {f : Mor X Y} (h : σ.epi f) : (V.map f).Epic :=
  (len_faithful D).epic_of_rk (by rw [e.rk,m.epi h,e.mass])

private theorem encompass (m : Seed σ L) (e : IsEnvelope L V)
    {X Y Z} (a : Mor X Z) (b : Mor Y Z) :
    ∃ (H : C) (j : Mor H Z) (a' : Mor X H) (b' : Mor Y H), σ.inc j ∧
      a' ≫ₐ j = a ∧ b' ≫ₐ j = b ∧
      (V.map j).range = (V.map a).range ⊔ (V.map b).range := by
  obtain ⟨B,g,hg,h0⟩ := m.efface Z
  have hz : V.map g = 0 := (len_faithful D).rk_eq_zero.mp ((e.rk g).trans h0)
  obtain ⟨H,j,p,hj,hp,h⟩ := σ.enlarge (bip.desc a b) hg
  refine ⟨H,j,bip.inl ≫ₐ bip.inr ≫ₐ p,bip.inr ≫ₐ bip.inr ≫ₐ p,hj,
    by simp [h], by simp [h], ?_⟩
  have hr {X Y} (a : Mor X Z) (b : Mor Y Z) :
      (V.map (bip.desc a b)).range = (V.map a).range ⊔ (V.map b).range := by
    rw [← (V.toAF.bipIso X Y).inv_epic.range_seq,V.toAF.bipIso_desc,bip.range_desc]
  rw [← (m.envelope_epi e hp).range_seq,← V.toAF.map_seq,h,
    hr,hz,Mor.range_zero,bot_sup_eq,hr]

theorem middle (m : Seed σ L) (e : IsEnvelope L V) (w : Rows V V)
    {p q r : Arr C} (u : Mor p r) (v : Mor q r) :
    ∃ (B : C) (c : Mor (src p) B) (i : Mor B (tgt p)),
      σ.inc i ∧ c ≫ₐ i = edge p ∧
      (w.ι p).Sends ((w.K.map u).pull (w.K.map v).range) (V.map c).ker ∧
      (w.π p).Sends (V.map i).range ((w.Q.map u).pull (w.Q.map v).range) := by
  /- Efface and add both images in the test target. -/
  obtain ⟨H,j,a,b,hj,ha,hb,hr⟩ := m.encompass e (edge r) (tgt.map v)
  obtain ⟨B,i,k,hi,hmono,hk,hpull⟩ := σ.pull (tgt.map u) hj
  obtain ⟨c,hc⟩ := hpull (edge p) (src.map u ≫ₐ a) (by rw [comm,Mor.seq_assoc,ha])
  have hc' : c ≫ₐ k = src.map u ≫ₐ a :=
    σ.cancel hj (by rw [Mor.seq_assoc,← hk,← Mor.seq_assoc,hc,comm,Mor.seq_assoc,ha])
  have hv : src.map v ≫ₐ a = edge q ≫ₐ b :=
    σ.cancel hj (by rw [Mor.seq_assoc,Mor.seq_assoc,ha,hb,comm])
  refine ⟨B,c,i,hi,hc,?_,?_⟩
  · have hm : (bip.lift (V.map i) (V.map k)).Monic := by
      rw [← V.toAF.bipIso_lift]
      exact (m.envelope_mono e hmono).seq (V.toAF.bipIso _ _).hom_monic
    /- The PP kernel maps to zero in both slots of the marked mono. -/
    rw [Mor.sends_iff_pull, ← Mor.pull_bot, ← hm.ker, bip.ker_lift,
      Mor.pull_inf, Mor.pull_inf, le_inf_iff]
    constructor
    · rw [← Mor.ker_seq (V.map c), ← V.toAF.map_seq,hc,← Mor.ker_seq,
        (w.exact_left p).seq_eq_zero,Mor.ker_zero]
      exact le_top
    · rw [← Mor.ker_seq (V.map c), ← V.toAF.map_seq,hc',V.toAF.map_seq,← Mor.ker_seq,
        ← Mor.seq_assoc, ← w.ker_nat, Mor.seq_assoc,Mor.ker_seq]
      apply Mor.pull_mono
      rw [Mor.range_le_ker_iff,← Mor.seq_assoc,w.ker_nat,Mor.seq_assoc,← V.toAF.map_seq,
        hv,V.toAF.map_seq,← Mor.seq_assoc,(w.exact_left q).seq_eq_zero,Mor.zero_seq]
  · /- In the cokernel row, the image through the pullback satisfies PP. -/
    rw [Mor.sends_iff_pull, ← Mor.seq_pull, ← w.coker_nat,
      Mor.seq_pull, ← Mor.push_le_iff, ← Mor.range_seq, ← V.toAF.map_seq, hk,
      V.toAF.map_seq]
    refine (Mor.range_seq_le ..).trans ?_
    rw [hr,← Mor.push_le_iff,Mor.push_sup,← Mor.range_seq,← Mor.range_seq,
      (w.exact_right r).seq_eq_zero, Mor.range_zero,bot_sup_eq,w.coker_nat]
    exact Mor.range_seq_le ..

omit [Abel A] [Measured A] in
private theorem pull_pp (F : AF C D) {X Y Z} (f : Mor X Y) (g : Mor Z Y) :
    (T.law.pull F).ppLen f g = (len D).sb ((F.map f).pull (F.map g).range) := by
  rw [TLaw.ppLen,TLaw.pull_mass,TLaw.pull_rk,TLaw.pull_rk,
    T.law_mass,T.law_rk,T.law_rk,Length.pull_range,← F.bipIso_desc,
    Length.rk_epic_seq _ (F.bipIso _ _).inv_epic]

theorem pp (m : Seed σ L) (e : IsEnvelope L V) (w : Rows V V)
    {p q r : Arr C} (u : Mor p r) (v : Mor q r) {d} (hp : σ.finite (edge p) d) :
    (T.law.pull w.K).ppLen u v ≤
      (T.law.pull w.Q).ppLen u v + (d - L.nullity (edge p)) := by
  rw [pull_pp,pull_pp]
  obtain ⟨B,c,i,hi,hc,hk,hq⟩ := m.middle e w u v
  obtain ⟨g,t,hg,ht,rfl⟩ := σ.factor hi (hc.symm ▸ hp)
  have pk : (len D).sb ((w.K.map u).pull (w.K.map v).range) ≤ g := by
    rw [← (len D).sb_push_monic (w.monic p)]
    refine ((len D).sb_mono (Mor.sends_iff_push.mp hk)).trans (le_trans ?_ (m.bound hg))
    rw [TLaw.nullity,← e.mass,← e.rk,
      le_sub_iff_add_le,(len D).ker_add_rk]
  have pq := (len D).sends_le hq
  rw [← (w.exact_right p).range] at pq
  change (len D).rk (V.map i) ≤ _ + (len D).rk (V.map (edge p)) at pq
  rw [e.rk,e.rk] at pq
  have h := m.bound ht
  rw [TLaw.nullity,← m.mass (σ.finite_inc hg)] at h
  rw [TLaw.nullity]
  linarith only [pk,pq,h]

theorem kernel_bound [TensorMeasured A] [Calc]
    (m : Seed σ L) (e : IsEnvelope L V) (w : Rows V V)
    {p : Arr C} {d} (hp : σ.finite (edge p) d) :
    KernelBound (arrAct S) (T.law.pull w.K) (T.law.pull w.Q) p
      (d - L.nullity (edge p)) := by
  intro a ha _ _ u v
  rw [sub_mul, ← m.compatible.nullity_scale]
  exact m.pp e w u v (σ.scale hp a ha)

end Seed
end OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Double

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Double

open Law ActionA
open Kronecker (src tgt)

variable {A C D E : Ac.{0}} [Tensor A] [Abel A] [Measured A]
variable {S : ActionA C A} {T : ActionA D A} {U : ActionA E A}
variable [Abel D] [Measured D]
variable {σ : System S} {L : TLaw C A} {V : ModFun S T}

omit [Abel A] [Measured A] [Measured D] in
/-- Differential kills composites of null arrows. -/
theorem Rows.kill {F G : ModFun S T}
    (w : Rows F G) (d : ModTrans w.K w.Q)
    {X Y Z} {f : Mor X Y} {g : Mor Y Z}
    (hf : F.map f = 0) (hg : G.map g = 0) :
    d.app (arr (f ≫ₐ g)) = 0 := by
  let p := arr f
  let q := arr (f ≫ₐ g)
  let u : Mor p q := Kronecker.mk (aid _) g (fun _ => (Mor.aid_seq _).symm)
  have hi : (w.ι p).Epic := by
    rw [Mor.epic_iff_range,(w.exact_left p).range]
    change (F.map f).ker = ⊤
    rw [hf,Mor.ker_zero]
  have hq : w.Q.map u = 0 := by
    apply (w.epic p).cancel.mp
    rw [← w.coker_nat,Mor.seq_zero]
    have hz : G.map (tgt.map u) = 0 := hg
    rw [hz,Mor.zero_seq]
  have he : (w.K.map u ≫ₐ w.ι q).Epic := by
    rw [w.ker_nat]
    refine hi.seq ?_
    change (F.map (aid (src p))).Epic
    rw [F.map_aid]
    exact (IsoA.refl _).hom_epic
  have hk : (w.K.map u).Epic := by
    intro x
    obtain ⟨y,hy⟩ := he ((w.ι q).act x)
    refine ⟨y,w.monic q ?_⟩
    simpa using hy
  change d.app q = 0
  apply hk.cancel.mp
  rw [d.natural,hq,Mor.seq_zero,Mor.seq_zero]

structure Twice (σ : System S) (L N : TLaw C A) : Prop where
  seed : Seed σ N
  mass (X) : N.mass X = 2 * L.mass X
  le {X Y} (f : Mor X Y) : 2 * L.rk f ≤ N.rk f

theorem Seed.of_ker_bound [TensorMeasured A] [DeformationAPI] (join : JoinPrinciple A)
    (m : Seed σ L)
    {F G : ModFun S T} (w : Rows F G) (d : ModTrans w.K w.Q)
    (ht : T.IsRealizable)
    (hf : ∀ {X Y} (f : Mor X Y), (len D).rk (F.map f) = L.rk f)
    (hg : ∀ {X Y} (f : Mor X Y), (len D).rk (G.map f) = L.rk f)
    (hk : ∀ {X Y} {f : Mor X Y} {r}, σ.finite f r →
      (len D).sb (d.app (arr f)).ker ≤ r - L.nullity f) :
    ∃ N, Twice σ L N := by
  obtain ⟨N,hn,rk⟩ := DeformationAPI.deform join ht (w.respects d)
  have eqn {X Y} (f : Mor X Y) : N.rk f =
      2 * L.rk f + (len D).rk (d.app (arr f)) := by
    rw [rk,Differential.rank,hf,hg,two_mul]; rfl
  have src_add {X Y} (f : Mor X Y) :
      len D (w.K (arr f)) + L.rk f = L.mass X := by
    have hm := hf (aid X)
    rw [F.map_aid, Length.rk_aid] at hm
    rw [← hf,← (len D).rk_monic (w.monic (arr f))]
    exact ((len D).rk_add (w.exact_left (arr f))).trans hm
  have tgt_add {X Y} (f : Mor X Y) :
      L.rk f + len D (w.Q (arr f)) = L.mass Y := by
    have hm := hg (aid Y)
    rw [G.map_aid, Length.rk_aid] at hm
    rw [← hg,← (len D).rk_epic (w.epic (arr f))]
    exact ((len D).rk_add (w.exact_right (arr f))).trans hm
  have full {X Y Z} {f : Mor X Y} (h : L.rk f = L.mass Z) (z : Z = X ∨ Z = Y) :
      N.rk f = 2 * L.mass Z := by
    suffices (len D).rk (d.app (arr f)) = 0 by rw [eqn,h,this,add_zero]
    apply le_antisymm _ ((len D).rk_nonneg _)
    rcases z with rfl|rfl
    · refine ((len D).rk_le_src _).trans ?_
      linarith only [h,src_add f]
    · refine ((len D).rk_le_tgt _).trans ?_
      linarith only [h,tgt_add f]
  have mass X : N.mass X = 2 * L.mass X := full (f := aid X) rfl (.inl rfl)
  refine ⟨N,⟨⟨hn,fun h => by rw [mass,mass,m.mass h],
    ?_, ?_, ?_, ?_⟩, mass, ?_⟩⟩
  · intro _ _ f h
    rw [mass,full (m.mono h) (.inl rfl)]
  · intro _ _ f h
    rw [mass,full (m.epi h) (.inr rfl)]
  · intro Z
    obtain ⟨Y,g,gi,gr⟩ := m.efface Z
    obtain ⟨X,f,fi,fr⟩ := m.efface Y
    have hz : F.map f = 0 := (len_faithful D).rk_eq_zero.mp ((hf f).trans fr)
    have hz' : G.map g = 0 := (len_faithful D).rk_eq_zero.mp ((hg g).trans gr)
    refine ⟨_,_,σ.seq fi gi,?_⟩
    rw [eqn,w.kill d hz hz',Length.rk_zero,add_zero,← hf,F.map_seq,hz,
      Mor.zero_seq, Length.rk_zero,mul_zero]
  · intro X Y f r h
    rw [TLaw.nullity,mass,eqn]
    have hk := hk h
    rw [TLaw.nullity] at hk
    linarith only [hk,src_add f,(len D).ker_add_rk (d.app (arr f))]
  · intro X Y f
    rw [eqn]
    exact le_add_of_nonneg_right ((len D).rk_nonneg _)

/-- Double using an optimal arrow-category joining. -/
theorem Seed.step [TensorMeasured A] [DeformationAPI] [EnvelopeAPI] [Calc]
    (join : JoinPrinciple A) (m : Seed σ L) :
    ∃ N, Twice σ L N := by
  obtain ⟨H,_,_,T,V,e,_⟩ := m.compatible.envelope
  obtain ⟨w⟩ := Rows.exists_rows V e.measured.right_exact
  obtain ⟨E,_,_,U,i,j,d,hu,_,hi,hj,hk⟩ :=
    joint join e.realizable e.realizable w.K w.Q
  exact m.of_ker_bound join (w.post i j hi.exact hj.exact) d hu
    (fun f => (hi.rk_eq (V.map f)).trans (e.rk f))
    (fun f => (hj.rk_eq (V.map f)).trans (e.rk f))
    (fun h => (hk _ _).mpr (m.kernel_bound e w h))

end OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Double

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Double

open Law Filter Topology
variable {A C : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A] [AllLengths A]
variable [Calc] {S : ActionA C A}

theorem compatible_scale {L : TLaw C A} (h : Compatible S L) {r : ℝ} (hr : 0 ≤ r) :
    Compatible S (fun t => r * L t) := by
  obtain ⟨a,rfl⟩ := AllLengths.exists_len (C := A) _ hr
  have hp : Compatible S (L.pull (S.right a)) :=
    h.pull _ ⟨fun X => S.swap X a, fun f g => S.swap_nat f (aid a) g⟩
  refine (congrArg (Compatible S) (funext fun t => ?_)).mp hp
  rw [hp.balanced t, h.balanced t, TLaw.pull_rk,mul_comm]
  simpa using! h.rk_map (t.pair S) (aid a)

omit [AllLengths A] in
theorem rk_le {L : TLaw C A} (h : Realizable L) {X Y} (f : Mor X Y) :
    L.rk f ≤ L.mass X := by
  obtain ⟨B,_,_,_,_,j,F,hj,rfl⟩ := Calc.represent h
  rw [observe_rk, observe_mass]
  exact (len _).rk_le_src _

omit [AllLengths A] in
private theorem seed_seq [DeformationAPI] [EnvelopeAPI]
    (join : JoinPrinciple A) {σ : System S} {L : TLaw C A} (m : Seed σ L) :
    ∃ P : ℕ → TLaw C A, P 0 = L ∧ (∀ n, Seed σ (P n)) ∧
      ∀ n, Twice σ (P n) (P (n+1)) := by
  choose F h using fun p : {L // Seed σ L} => p.2.step join
  let a : ℕ → {L // Seed σ L} := Nat.rec ⟨L,m⟩ (fun _ x => ⟨F x,(h x).seed⟩)
  exact ⟨fun n => (a n).1,rfl,fun n => (a n).2, fun n => h (a n)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Double

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Double
open Law Filter Topology

theorem amplification [Calc] [DeformationAPI] [EnvelopeAPI] : AmplificationAPI := by
  constructor
  intro A C _ _ _ _ _ join S σ L m
  obtain ⟨P,h₀,hm,step⟩ := seed_seq join m
  let c (n : ℕ) : ℝ := (1/2) ^ n
  have hc n : 0 ≤ c n := pow_nonneg (by norm_num) _
  let q (n : ℕ) : TLaw C A := fun t => c n * P n t
  have hq n : Compatible S (q n) := compatible_scale (hm n).compatible (hc n)
  have hc' n x : c n * x = c (n+1) * (2*x) := by unfold c; rw [pow_succ]; ring
  have mass n X : (q n).mass X = L.mass X := by
    change c n * (P n).mass X = _
    induction n with
    | zero => rw [h₀]; simp [c]
    | succ n ih => rw [(step n).mass, ← hc', ih]
  let Q : TLaw C A := fun t => ⨆ n, q n t
  have ht t : Tendsto (fun n => q n t) atTop (𝓝 (Q t)) := by
    refine tendsto_atTop_ciSup (monotone_nat_of_le_succ ?_) ?_
    · intro n
      rw [(hq n).balanced, (hq _).balanced]
      exact (hc' n _).trans_le
        (mul_le_mul_of_nonneg_left ((step n).le (t.pair S.toBiAF)) (hc _))
    · refine ⟨L.mass t.left.src * len A t.right.src, ?_⟩
      rintro _ ⟨n,rfl⟩
      rw [← mass n]
      exact (hq n).realizable.le_src t
  have hQ : Compatible S Q :=
    (isClosed_compatible S).mem_of_tendsto (tendsto_pi_nhds.mpr ht) (Eventually.of_forall hq)
  have massQ X : Q.mass X = L.mass X :=
    tendsto_nhds_unique (ht _) (tendsto_const_nhds.congr'
      (Eventually.of_forall (fun n => (mass n X).symm)))
  refine ⟨Q,hQ,massQ,?_⟩
  intro X Y f d h
  refine le_antisymm ((rk_le hQ.realizable f).trans_eq (massQ X)) ?_
  have hl : Tendsto c atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hr : Tendsto (fun n => (q n).rk f + c n * d) atTop (𝓝 (Q.rk f)) := by
    have : Tendsto (fun n => (q n).rk f) atTop (𝓝 (Q.rk f)) := ht _
    simpa using this.add (hl.mul_const d)
  refine ge_of_tendsto hr (Eventually.of_forall fun n => ?_)
  rw [← mass n]
  change c n * (P n).mass X ≤ c n * (P n).rk f + _
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mp ((hm n).bound h)) (hc n)

end OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Double

module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SceneFilmback
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Machine.Rewind
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MixerLamp
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tarmac

/-! # Amplifying the lamps -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open scoped Ac Topology
open Filter

variable {I : Type} {M : Machine I}

structure Slipstream (s : Station I) (v : Viewer M) (E : ∀ i, M.N i) (r : ℝ) : Prop where
  full (i) : (v.lamp i).Full
  nonneg : 0 ≤ r
  tends : Tendsto (fun i => (M.bench i).rank (E i)) s.U.f (𝓝 r)

namespace Slipstream

variable {s : Station I} {v : Viewer M} {E : ∀ i, M.N i} {r}
    (p : Slipstream s v E r)

def power (i) := (p.full i).runs.some

abbrev AFy (i) := (p.power i).T.right (E i)

def travel : AnnualRelay s.U (fun i => (v.lamp i).film) s.U (fun i => (v.lamp i).film) r where
  index := id
  year := p.AFy
  exact i := ((p.power i).scales _).exact
  short := .of_forall (fun i X h => by
    have z := (p.full i).cylinder_scalar (p.power i) (p.full i).wr X (E i)
    change (v.lamp i).τ.app X = 0 at h
    rw [h, AF.map_zero] at z
    exact z.symm)
  nonneg := p.nonneg
  scale X c h := by
    rw [mul_comm]
    exact (h.mul p.tends).congr fun i => ((p.full i).cylinder_ν (p.power i) (X i) (E i)).symm

abbrev Via (M : Machine I) (E : ∀ i, M.N i) (a b : Batch M.N) :=
  ∀ i, IsoA (M.value a i ⊗ₒ E i) (M.value b i)

variable {a b c d : Batch M.N} (k : Via M E a b)

/-- Annual square at a battery. -/
def Square (l : Via M E c d) (f : MX M a c) (g : MX M b d) : Prop :=
  ∀ i m, (M.bench i).A.wr (f.fire i m) (E i) ≫ₐ (M.bench i).F.map (l i).hom =
    (M.bench i).F.map (k i).hom ≫ₐ g.fire i m

def pulse (i) : IsoA (p.AFy i (v.obj a i)) (v.obj b i) :=
  ((p.power i).move _ _).trans ((v.lamp i).eval.iso (k i))

theorem beats (l : Via M E c d) {f g} (h : Square k l f g) (i) :
    (p.AFy i).map (v.map f i) ≫ₐ (p.pulse l i).hom =
      (p.pulse k i).hom ≫ₐ v.map g i := by
  let e := (v.lamp i).eye
  let x := f.fire i (v.mask i)
  let y := g.fire i (v.mask i)
  change (p.AFy i).map (e.map x) ≫ₐ ((p.power i).move _ _).hom ≫ₐ
      e.map ((M.bench i).F.map (l i).hom) =
    (((p.power i).move _ _).hom ≫ₐ e.map ((M.bench i).F.map (k i).hom)) ≫ₐ e.map y
  rw [← Mor.seq_assoc,(p.power i).wr_eq,Mor.seq_assoc,Mor.seq_assoc,← e.map_wr,
    ← e.map_seq,← e.map_seq,h]

variable [Serre.Available.{0}]

abbrev relay : AirRelay s v.lamp := p.travel.relay

set_option backward.isDefEq.respectTransparency.types false in
def bear : Filmback.Across v p.relay a b where
  hom := (air s v.lamp).fuse.map (fun i => (p.pulse k i).hom)
  inv := (air s v.lamp).fuse.map (fun i => (p.pulse k i).inv)
  hom_inv := by rw [← Fuse.map_seq]; simp only [IsoA.hom_inv, Fuse.map_aid]; rfl
  inv_hom := by rw [← Fuse.map_seq]; simp only [IsoA.inv_hom, Fuse.map_aid]

theorem bears (l : Via M E c d) {f g} (h : Square k l f g) :
    p.relay.af.map (v.airMap s f) ≫ₐ (p.bear l).hom =
      (p.bear k).hom ≫ₐ v.airMap s g := by
  let F := (air s v.lamp).fuse
  have hm : p.relay.af.map (v.airMap s f) = F.map (fun i => (p.AFy i).map (v.map f i)) :=
    p.travel.map _
  rw [hm]
  change F.map _ ≫ₐ F.map _ = F.map _ ≫ₐ F.map _
  rw [← Fuse.map_seq,← Fuse.map_seq]
  exact congrArg F.map (funext (p.beats k l h))

def Recut := ∀ i, M.Rewinds i (a i) (b i) (E i) (k i).hom

omit [Serre.Available] in
theorem wash (P : Plate v.lamp) (h : Recut k) (i) :
    (p.pulse k i).hom.push ((p.AFy i).sub (P.claim (Office.forms M a) i)) =
      P.claim (Office.forms M b) i := by
  change (((p.power i).move _ _).hom ≫ₐ _).push _ = _
  have g := (p.full i).toGood.bright
  rw [Mor.seq_push,← (p.power i).cyl_def,g.cyl_eq]
  exact (h i).packet g P (fun _ _ e => congrArg (fun d => Office.file M i (undeg d)) e)

theorem cut (P : Plate v.lamp) (h : Recut k) :
    (p.bear k).hom.push (p.relay.af.sub (P.airClaim s (Office.forms M a))) =
      P.airClaim s (Office.forms M b) := by
  let F := (air s v.lamp).fuse
  have hm : p.relay.af.sub (P.airClaim s (Office.forms M a)) =
      F.cut (fun i => (p.AFy i).sub (P.claim (Office.forms M a) i)) :=
    p.travel.cut _
  rw [hm]
  change (F.map (fun i => (p.pulse k i).hom)).push _ = _
  rw [← Fuse.cut_push]
  exact congrArg F.cut (funext (p.wash k P h))

end Slipstream
end OAI.NumberTheory.Langlands.LatticeModifications.PIT

/-! ## Battery leg of a switch -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open scoped Ac Topology
open Filter

variable {I : Type} {M : Machine I}

namespace Stamp

def overdrive (a : Stamp M) (E : Battery M) : Stamp M :=
  ⟨a.mark, fun i => a.aux i ⊗ₒ E i⟩

variable {a b : Stamp M} {s : Station I}

theorem assist {r : ℝ} (u : a.Scaled s 1) (v : b.Scaled s r) (pos : 0 < r) :
    ∃ E : Battery M,
      Tendsto (fun i => (M.bench i).rank (E i)) s.U.f (𝓝 r) ∧
      (a.overdrive E).Scaled s r ∧ (a.overdrive E).Balanced s b := by
  choose E z using fun i =>
    (M.bench i).has_rank (max (b.scale s i / a.scale s i) 0) (le_max_right ..)
  have eq : ∀ᶠ i in s.U.f, (a.overdrive E).scale s i = b.scale s i := by
    filter_upwards [u.tends.eventually (lt_mem_nhds zero_lt_one), v.tends.eventually
      (lt_mem_nhds pos)] with i m n
    have m' : 0 < a.scale s i := m
    have n' : 0 < b.scale s i := n
    change s.unit a.mark i * (M.bench i).rank (a.aux i ⊗ₒ E i) = _
    rw [Bench.rank_tensor,← mul_assoc,z, max_eq_left (div_pos n' m').le]
    exact mul_div_cancel₀ _ m'.ne'

  obtain ⟨c,hc⟩ := v.scale_bound
  have m : (a.overdrive E).Lies s :=
    ⟨u.allowed,u.mark,u.spare,c, (hc.and eq).mono (fun _ h => h.2.le.trans h.1)⟩
  refine ⟨E,?_,⟨m,v.tends.congr' (eq.mono (fun _ h => h.symm))⟩, m,v.toLies,eq⟩
  have h := (v.tends.div u.tends one_ne_zero).max (tendsto_const_nhds (x := (0 : ℝ)))
  rw [div_one,max_eq_left pos.le] at h
  exact h.congr (fun i => (z i).symm)

end Stamp

open _root_.CategoryTheory DG

variable {D ι T : Type} [AddCommGroup D] [SmallCategory T]
    {B : Playbill M D ι} {G : Graph}

namespace Punch

variable (X : Punch B G T)

/-- Passive enhancement on wires when amplifying stamp. -/
structure Flywheel (a : Stamp M) (E : Battery M) where
  via (x : X.Dot) : Slipstream.Via M E (x.plate a).box (x.plate (a.overdrive E)).box
  cuts (x) : Slipstream.Recut (via x)
  square {x y} (e : X.Edge x y) :
    Slipstream.Square (via x) (via y) (e.map a) (e.map (a.overdrive E))

end Punch
end OAI.NumberTheory.Langlands.LatticeModifications.PIT

namespace OAI.NumberTheory.Langlands.LatticeModifications

open PIT _root_.CategoryTheory DG

class FlywheelFactory : Prop where
  makes {I D ι T : Type} [AddCommGroup D] [SmallCategory T]
    {M : Machine I} {B : Playbill M D ι} {G : Graph}
    (X : Punch B G T) (a E) : Nonempty (X.Flywheel a E)

namespace PIT

open scoped Ac

variable {I D ι T : Type} [AddCommGroup D] [SmallCategory T]
    {M : Machine I} {B : Playbill M D ι} {G : Graph}
    {X : Punch B G T} [Serre.Available.{0}] {v : Viewer M}
    {E : Battery M} {r : ℝ}

/-- Battery compatibility of a filmback on all passive battery rewinds. -/
def Playbill.Film.Boosts (k : B.Film v) :=
  ∀ {E r} (p : Slipstream B.edict.st v E r) {x y}
    (hx : Valuable B.edict.st B.edict.head x) (hy : Valuable B.edict.st B.edict.head y),
    x.tag = y.tag → ∀ {h : Slipstream.Via M E x.box y.box},
      Slipstream.Recut h → k.Exposes hx hy (p.bear h)

omit [AddCommGroup D] in
theorem Playbill.ClearView.boosts (c : B.ClearView v) : c.film.Boosts :=
  fun _ _ _ _ => by intros; exact c.exposes ..

theorem Playbill.Posted.boosts {o} (c : B.Posted o) : c.film.Boosts := by
  intro _ _ p x y hx hy h via j
  refine c.exposes _ _ _ (fun k => ?_)
  change _ = (o.rate y k).airClaim _ _
  have l : o.rate x k = o.rate y k := by rw [Office.rate,Office.rate,h]
  rw [← l]
  exact p.cut _ _ j

def Punch.Flywheel.wire {a} (f : X.Flywheel a E)
    (p : Slipstream B.edict.st v E r)
    {k : B.Film v} (g : k.Boosts) (ha : X.Good a) (hb : X.Good (a.overdrive E)) :
    X.Wire k p.relay ha hb where
  iso {x} _ := p.bear (f.via x)
  cuts {x} h := g p (ha h) (hb h) rfl (f.cuts x)
  natural e _ _ := p.bears _ _ (f.square e)

end PIT
end OAI.NumberTheory.Langlands.LatticeModifications


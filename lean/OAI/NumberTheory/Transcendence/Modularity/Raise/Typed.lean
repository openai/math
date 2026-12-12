module

public import OAI.NumberTheory.Transcendence.Modularity.Raise.Correction
public import OAI.NumberTheory.Transcendence.Modularity.Pat.Probes

/-!
Type conditions at tame primes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

open Nat (Primes)

namespace Raising

open JL GLq Filter
open scoped Topology

variable {p q r : Primes} {S : Finset Primes}

variable {D : Definite S} {P : Panel} {e : Entry}

structure Shape (p : Primes) (P : Panel) (S : Finset Primes) : Prop where
  tame : P.Tame p
  odd : Odd S.card
  rule {r : Primes} : r ≠ p → (r ∉ S ↔ (P r).Basic)

lemma Shape.st (a : Shape p P S) (hr : r ≠ p) (k : r ∈ S) :
    ∃ z, P r = .st z := by
  cases h : P r with
  | basic => exact ((a.rule hr).mpr ⟨_, h⟩ k).elim
  | st => exact ⟨_, rfl⟩

lemma Shape.sph (a : Shape p P S) (hr : r ≠ p) (hs : P r = .sph) :
    r ∉ S :=
  (a.rule hr).mpr ⟨_, hs⟩

variable {π σ : Form S}

def Tagged (π : Form S) (k : r ∉ S) (b : Probe r) (v : π) : Prop :=
  ∃ (t : Test ℂ (GLq r)) (_ : b = .basic t) (F : t.Hom (here π k)) (w : t.rep), F w = v

namespace Tagged

variable {k : r ∉ S} {b : Probe r} {v : π}

lemma map (a : Tagged π k b v) (ok : b.Good) (L : π →ₗ[ℂ] σ)
    (m : ∀ x ∈ K r, ∀ y, L (π.ρ (sg k x) y) = σ.ρ (sg k x) (L y)) :
    Tagged σ k b (L v) := by
  obtain ⟨t, rfl, F, w, rfl⟩ := a
  have le : t.H ≤ K r := ok
  let G : ((here π k).res' t.H).Hom' ((here σ k).res' t.H) :=
    ⟨L, fun x => LinearMap.ext (m x (le x.2))⟩
  exact ⟨_, rfl, G.comp' F, w, rfl⟩

lemma sph_iff : Tagged π k .sph v ↔ v ∈ sphere π k := by
  constructor
  · rintro ⟨t, e, F, w, rfl⟩
    obtain rfl := Probe.basic.inj e
    have h := Test.hom_mem_fixed _ F w
    rw [Test.triv_ker] at h
    exact h
  · intro hv
    obtain ⟨F, h⟩ := (Test.trivHom (co_K r) (here π k)).surjective ⟨v, hv⟩
    have e := congrArg Subtype.val h
    rw [Test.trivHom_apply] at e
    exact ⟨_, rfl, F, _, e⟩

lemma hits (a : Tagged π k b v) (n : v ≠ 0) (pk : Packet π e) :
    b.Hits p e := by
  obtain ⟨t, rfl, F, w, rfl⟩ := a
  obtain ⟨L, h⟩ := (pk.split k).exists_detect n
  exact (t.mult_pos_iff (pk.split k).ai.adm).mpr ⟨t.homMap L F, w, h⟩

end Tagged

lemma Tagged.cyclic {k : r ∉ S} {h : q ∉ S} {v w : π} {b}
    (a : Tagged π k b v) (ok : b.Good) (ne : r ≠ q)
    (hw : w ∈ (here π h).cyclic v) : Tagged π k b w := by
  obtain ⟨t, c, e⟩ := Rep.mem_cyclic_iff.mp hw
  let L := ∑ g ∈ t, c g • π.ρ (sg h g)
  have eq : L v = w := by dsimp only [L]; rw [LinearMap.sum_apply]; exact e
  rw [← eq]
  refine a.map ok L (fun x _ y => ?_)
  simp only [L, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  exact Finset.sum_congr rfl fun g _ => congrArg _
    (local_away k π (split_sg_of_ne h ne g) x y)

namespace Packet

variable (a : Shape p P S) (pk : Packet π e) (t : P.Tests p e)
include a pk t

lemma find_one (hr : r ≠ p) (k : r ∉ S) {v : π} (n : v ≠ 0) :
    ∃ w ∈ (here π k).cyclic v, w ≠ 0 ∧ Tagged π k (P r) w := by
  obtain ⟨b, e⟩ := (a.rule hr).mp k
  have h := t r hr
  rw [e, Probe.basic_hits] at h
  obtain ⟨F, w, nw⟩ := (b.mult_pos_iff (pk.split k).ai.adm).mp h
  obtain ⟨L, i, c⟩ := (pk.split k).exists_range_cyclic n
  exact ⟨L (F w), c ⟨_, rfl⟩, fun z => nw (i (z.trans (map_zero L).symm)),
    b, e, b.homMap L F, w, rfl⟩

lemma find_all [Nontrivial π] (sm : π.IsSmooth) :
    ∃ v : π, v ≠ 0 ∧ ∀ r, r ≠ p → ∀ k : r ∉ S, Tagged π k (P r) v := by
  let goal (v : π) r := r ≠ p → ∀ k : r ∉ S, Tagged π k (P r) v
  obtain ⟨v, n⟩ := exists_ne (0 : π)
  have bad : {r | ¬goal v r}.Finite := show ∀ᶠ r in cofinite, goal v r from by
    filter_upwards [eventually_sg (sm v), a.tame.ae] with r fix h hr k
    rw [h, Tagged.sph_iff]
    exact mem_sphere.mpr (fix k)
  have step (s : Finset Primes) :
      ∃ w, w ≠ 0 ∧ ∀ r, r ∈ s ∨ goal v r → goal w r := by
    induction s using Finset.induction_on with
    | empty => exact ⟨v, n, fun r h => h.resolve_left (Finset.notMem_empty r)⟩
    | @insert r s _ ih =>
      obtain ⟨w, nw, hw⟩ := ih
      by_cases e : goal w r
      · refine ⟨w, nw, fun i h => ?_⟩
        rw [Finset.mem_insert, or_assoc] at h
        rcases h with rfl|h
        · exact e
        · exact hw i h
      unfold goal at e
      push Not at e
      obtain ⟨hr, k, -⟩ := e
      obtain ⟨y, c, n, f⟩ := find_one a pk t hr k nw
      refine ⟨y, n, fun i h hi l => ?_⟩
      by_cases ne : i = r
      · subst i; exact f
      rw [Finset.mem_insert, or_assoc] at h
      exact (hw i (h.resolve_left ne) hi l).cyclic (a.tame.good i hi) ne c
  obtain ⟨w, nw, h⟩ := step bad.toFinset
  exact ⟨w, nw, fun r => h r (or_iff_not_imp_right.mpr fun x => bad.mem_toFinset.mpr x)⟩

variable [Packets] [Theory]

lemma fixed_of_ram (hr : r ≠ p) (k : r ∈ S) (v : π) :
    UnitsFixed π k v := by
  obtain ⟨z, b⟩ := a.st hr k
  have h := t r hr
  rw [b, Probe.st_hits_iff] at h
  obtain ⟨χ, st, u, -⟩ := h
  intro x hx
  have ord : ordq r (Dq.nrd r x) = 0 := by rw [ordq_def]; exact (Dq.mem_U r).mp hx
  rw [pk.ram k st, X_split, ord, zpow_zero, mul_one, u]
  exact one_smul ℂ v

end Packet

def uniform (π : Form S) (k : r ∈ S) : Module.End ℂ π :=
  π.ρ (rg k (Dq.uniformizer r))

lemma Packet.uniform_eq (pk : Packet π e) (k : r ∈ S) {χ}
    (st : IsSt (e.loc r) χ) (v : π) :
    uniform π k v = χ (πq r) • v := by
  have m : Dq.nrd r (Dq.uniformizer r) = πq r := Units.ext (by rw [val_πq, Dq.nrd_uniformizer])
  rw [uniform, pk.ram k st, m]

/-- Type conditions away from p, q (+ units fixed at ramified places
other than p; q split in application). -/
structure Typed (p q : Primes) (P : Panel) (π : Form S) (v : π) : Prop where
  split {r : Primes} : r ≠ p → r ≠ q → ∀ k : r ∉ S, Tagged π k (P r) v
  ram {r : Primes} : r ≠ p → ∀ k : r ∈ S, UnitsFixed π k v

lemma Packet.typed [Packets] [Theory] (pk : Packet π e) [Nontrivial π] (sm : π.IsSmooth)
    (a : Shape p P S) (t : P.Tests p e)
    (hp : q ≠ p) (hs : P q = .sph) (h : q ∉ S) :
    ∃ v : π, v ≠ 0 ∧ v ∈ sphere π h ∧ Typed p q P π v := by
  obtain ⟨v, n, f⟩ := Packet.find_all a pk t sm
  have b := f q hp h
  rw [hs, Tagged.sph_iff] at b
  exact ⟨v, n, b, fun hr _ => f _ hr, fun hr k => Packet.fixed_of_ram a pk t hr k v⟩

namespace Typed
variable {v : π}

lemma sph (t : Typed p q P π v) (hr : r ≠ p) (ne : r ≠ q)
    (k : r ∉ S) (b : P r = .sph) : v ∈ sphere π k := by
  have h := t.split hr ne k
  rwa [b, Tagged.sph_iff] at h

lemma map (t : Typed p q P π v) (a : Shape p P S)
    (L : π.Hom' σ) : Typed p q P σ (L v) where
  split hr ne k := (t.split hr ne k).map (a.tame.good _ hr) L.toLinearMap
    (fun _ _ _ => L.isIntertwining _ _ _ _)
  ram hr k x hx := (L.isIntertwining _ _ _ _).symm.trans (congrArg _ (t.ram hr k x hx))

lemma respects {H : Subgroup (DAd S)} {v : D.aut}
    (t : Typed p q P D.aut v) (a : Shape p P S)
    (b : Big p D H) {F} (m : Respects q H F) :
    Typed p q P D.aut (F v) where
  split hr ne k := (t.split hr ne k).map (a.tame.good _ hr) F
    (fun x hx => m _ ⟨(b.full k hr).single hx, split_sg_of_ne k ne.symm x⟩)
  ram hr k x hx := (m _ ⟨b.ram k hr x hx, split_rg k x⟩ _).symm.trans
    (congrArg _ (t.ram hr k x hx))

end Typed

/-! ## Operators to observe -/

open Arith Arith.Local

inductive Watch (S : Finset Primes) (p q : Primes) (P : Panel)
  | T {r : Primes} (k : r ∉ S) (hr : r ≠ p) (ne : r ≠ q) (b : P r = .sph)
  | S {r : Primes} (k : r ∉ S) (hr : r ≠ p) (ne : r ≠ q) (b : P r = .sph)
  | U {r : Primes} (k : r ∈ S) (hr : r ≠ p) (z : ℤ) (b : P r = .st z)
  | W

def op (π : Form S) (h : q ∉ S) : Watch S p q P → Module.End ℂ π
  | .T k .. => heck π k
  | .S k .. => cent π k
  | .U k .. => uniform π k
  | .W => fricke π h

def target (ρ : Res p) (s : ℤ) : Watch S p q P → ℂ
  | .T (r := r) .. => (ρ.tr (FrobQ r)).val
  | .S .. => 1
  | .U _ _ z _ => z
  | .W => -(s : ℂ)

lemma bounded_op (h : q ∉ S) (w : Watch S p q P) : Bounded p (op D.aut h w) := by
  cases w
  · exact bounded_heck _
  all_goals exact bounded_act _

lemma integral_target (ρ : Res p) (s : ℤ) (w : Watch S p q P) : Integral p (target ρ s w) := by
  cases w
  · exact Integral.natCast _ _
  · exact Integral.one _
  · exact Integral.intCast _ _
  · exact (Integral.intCast _ _).neg

lemma map_op (h : q ∉ S) (L : π.Hom' σ) (w : Watch S p q P) (v) :
    L (op π h w v) = op σ h w (L v) := by
  cases w
  · exact (local_map _ L).map_heck v
  all_goals exact L.isIntertwining _ _ _ v

lemma op_eig_map (h : q ∉ S) (L : π.Hom' σ) {w : Watch S p q P} {v} {z : ℂ}
    (e : op π h w v = z • v) : op σ h w (L v) = z • L v := by
  rw [← map_op, e, map_smul]

variable {ρ : Res p} {s : ℤ} {h : q ∉ S}

namespace Packet

variable [Packets] [Theory]
variable {v : π} (pk : Packet π e) (n : v ≠ 0)
  (t : Typed p q P π v) (cyc : Cycle π h v)
include pk n t cyc

lemma eigen (w : Watch S p q P) : ∃ z : ℂ, op π h w v = z • v := by
  cases w with
  | T k hr ne b => exact ⟨_, pk.heck_eq (t.sph hr ne k b)⟩
  | S k hr ne b => exact ⟨_, pk.cent_eq (t.sph hr ne k b)⟩
  | U k hr =>
    obtain ⟨χ, st, -⟩ := pk.fixed k n (t.ram hr k)
    exact ⟨_, pk.uniform_eq k st v⟩
  | W =>
    obtain ⟨χ, -, -, m⟩ := pk.cycle_st cyc n
    exact ⟨_, m⟩

lemma success (a : Shape p P S)
    (m : ∀ w : Watch S p q P, ∀ z : ℂ, op π h w v = z • v → Close p z (target ρ s w)) :
    e.Residual ρ ∧ (P.set q (.st s)).Tests p e := by
  constructor
  · filter_upwards [a.tame.ae, eventually_cofinite_ne p, eventually_cofinite_ne q]
      with r b hr ne
    have k := a.sph hr b
    have sp := t.sph hr ne k b
    exact ⟨(m (.T k hr ne b) _ (pk.heck_eq sp)).red (Red.val _),
      (m (.S k hr ne b) _ (pk.cent_eq sp)).red (Red.one _)⟩
  intro r hr
  by_cases ne : r = q
  · subst r
    obtain ⟨χ, st, u, eig⟩ := pk.cycle_st cyc n
    have cl := (m .W _ eig).neg
    rw [target, neg_neg, neg_neg] at cl
    rw [Panel.set_self, Probe.st_hits_iff]
    exact ⟨χ, st, u, cl⟩
  rw [Panel.set_ne _ ne]
  by_cases k : r ∈ S
  · obtain ⟨z, b⟩ := a.st hr k
    obtain ⟨χ, st, u⟩ := pk.fixed k n (t.ram hr k)
    rw [b, Probe.st_hits_iff]
    exact ⟨χ, st, u, m (.U k hr z b) _ (pk.uniform_eq k st v)⟩
  · exact (t.split hr ne k).hits n pk

end Packet

variable [ProductTheory] [Packets] [JLResult] [Theory]

lemma Piece.read (a : Shape p P S) (b : Piece D)
    {y : D.aut} (ty : Typed p q P D.aut y) (cy : Cycle D.aut h y)
    {k : r ∉ S} (sp : y ∈ sphere D.aut k)
    {z : b.π} (eq : z = b.pr (gap D.aut k y)) (n : z ≠ 0) :
    (∃ f, Packet b.π (two f)) ∧ Typed p q P b.π z ∧ Cycle b.π h z := by
  have m := local_map k b.pr
  have e := eq.trans (m.map_gap y)
  rcases b.classify a.odd with ab | ⟨f, pk⟩
  · exact (n (e.trans (ab.gap_zero (m.on_sphere sp)))).elim
  · obtain ⟨L, d⟩ : ∃ L : D.aut.Hom' b.π, z = L y := by
      rw [e, pk.gap_eq (m.on_sphere sp)]
      exact ⟨(_ : ℂ) • b.pr, rfl⟩
    rw [d]
    exact ⟨⟨f, pk⟩, ty.map a L, cy.map (local_map h L)⟩

theorem extract [Definite.Theory] [JLSS] (a : Shape p P S)
    {x y : D.aut} (nx : ¬Near p x 0)
    (approx : ∀ w : Watch S p q P, Near p (op D.aut h w x) (target ρ s w • x))
    (cl : Near p y x) (ty : Typed p q P D.aut y) (cy : Cycle D.aut h y)
    {k : r ∉ S} (sp : y ∈ sphere D.aut k) (unit : GapUnit p k x) :
    (P.set q (.st s)).Fires ρ := by
  obtain ⟨ι, _, b, dec⟩ := decompose (gap D.aut k y)
  let z (i : ι) := (b i).pr (gap D.aut k y)
  let terms i := (b i).inc (z i)
  have eig (w : Watch S p q P) (i : ι) :
      ∃ d : ℂ, op D.aut h w (terms i) = d • terms i := by
    by_cases n : z i = 0
    · exact ⟨0, by simp [terms, n]⟩
    obtain ⟨⟨_, pk⟩, t, c⟩ := (b i).read a ty cy sp rfl n
    obtain ⟨d, e⟩ := pk.eigen n t c w
    exact ⟨d, op_eig_map h _ e⟩
  obtain ⟨d, id, g⟩ := unit
  have span : Near p (∑ i, d • terms i) x := by
    have cl' := ((bounded_gap k).near cl).smul id
    rw [g, ← dec, Finset.smul_sum] at cl'
    exact cl'
  obtain ⟨i, nt, m⟩ := separate _ _ (bounded_op h) (integral_target ρ s)
    nx approx terms eig _ (fun _ => d) span
  have n : z i ≠ 0 := fun e => nt (by simp [terms, e])
  obtain ⟨⟨f, pk⟩, t, c⟩ := (b i).read a ty cy sp rfl n
  exact ⟨f, pk.success n t c a (fun w d e => m w d (op_eig_map h _ e))⟩

end Raising
end OAI.NumberTheory.Transcendence.Modularity

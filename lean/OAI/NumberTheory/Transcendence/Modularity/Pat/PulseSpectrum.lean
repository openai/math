module

public import OAI.NumberTheory.Transcendence.Modularity.Pat.PulseSpot
public import OAI.NumberTheory.Transcendence.Modularity.Pat.Fixed

/-!
# Atoms in the clean symbol space

In characteristic zero the desired subspace (called `clean`) is
the one spanned by images of residual cuspidal packets, with the
indicated test columns and signs.

Here we arrange the elementary linear algebra. Generators ("atoms")
from columns in individual packets. Conversely, dimensions and
traces via directness (formulated as injective `play` map on tuples).
We also spell out coker control for unrestricted atoms, from Betti input.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Nat (Primes)
open Filter

namespace OAI.NumberTheory.Transcendence.Modularity.Pat.Pulse

open Arith Arith.Local GLAd
open scoped CScalar


variable {p : Primes} {m i : ℕ}

/-! ## Atoms -/

abbrev form (i : ℕ) (f : NF m) : Entry := ⟨m,i,f⟩

/-- Packet inclusion, at a designated copy. -/
def put (i : ℕ) (f : NF m) (d : Fin 2) :
    (form i f).gl.Hom' (doubled m i) :=
  Rep.piLift (fun e => if d = e then (form i f).incl else 0)

theorem put_apply (f : NF m) (d : Fin 2) (x) (e) :
    put i f d x e = if d = e then (form i f).incl x else 0 := by
  rw [put, Rep.piLift_apply]
  split <;> rfl

section

variable [Packets]
open Classical

def hear (i : ℕ) (f : NF m) (d : Fin 2) :
    (doubled m i).Hom' (form i f).gl :=
  (Rep.dsumProj (A.twistedParts m i) f).comp'
    ((Rep.Equiv'.hom' (A.twistedDecomp m i).symm).comp' (Rep.piProj _ d))

theorem hear_apply (f : NF m) (d : Fin 2) (x) :
    hear i f d x = Rep.dsumProj (A.twistedParts m i) f
      ((A.twistedDecomp m i).symm (x d)) :=
  rfl

theorem hear_put (f : NF m) (d : Fin 2) (x) :
    hear i f d (put i f d x) = x := by
  rw [hear_apply, put_apply, ite_eq_left rfl, ← A.twistedDecomp_In,
    Representation.Equiv.symm_apply_apply, Rep.dsumProj_In]

theorem hear_put_ne {f g : NF m} {d e : Fin 2} (h : (f,d) ≠ (g,e)) (x) :
    hear i f d (put i g e x) = 0 := by
  rw [hear_apply, put_apply]
  split
  · rw [← A.twistedDecomp_In, Representation.Equiv.symm_apply_apply, Rep.dsumProj_In_of_ne]
    exact fun he => h (Prod.ext he ‹e = d›.symm)
  · rw [map_zero, map_zero]

theorem doubled_ext {x y : doubled m i}
    (h : ∀ f d, hear i f d x = hear i f d y) : x = y :=
  funext fun d => (A.twistedDecomp m i).symm.injective
    (Rep.dsum_ext _ fun f => h f d)

end

variable {J : Type} (E : EichlerMap p m i)

/-- Embed columns as symbols. -/
def sing : (J → doubled m i) →ₗ[ℂ] Sheet m J ℂ where
  toFun x a b c := E.j (x c) a b
  map_add' x y := by funext a b c; simp only [Pi.add_apply, map_add]
  map_smul' z x := by funext a b c; simp only [Pi.smul_apply, map_smul, RingHom.id_apply]

theorem sing_injective :
    Function.Injective (sing (J := J) E) := by
  intro x y h
  exact funext fun c => E.inj (funext fun a => funext fun b => congrFun (congrFun (congrFun h a) b) c)

variable {t : Test ℂ GLAd} {hk : t.H ≤ K}

theorem cols_map {π σ : Rep.{0} ℂ GLAd} (f : π.Hom' σ)
    {x} (hx : t.AreColumns π x) : t.AreColumns σ (f ∘ x) := by
  intro g j
  simp only [Function.comp_apply, ← f.map_ρ, hx g j, map_sum, map_smul]

theorem sing_mem (x) :
    sing E x ∈ sheets p m i (algebraMap _ ℂ) t hk ↔ t.AreColumns (doubled m i) x := by
  rw [sheets, mem_ww_iff]
  change ((∀ j, IsSymbol (E.j (x j))) ∧ t.AreColumns _ (E.j ∘ x)) ↔ _
  refine ⟨fun h g j => E.inj ?_, fun h => ⟨fun _ => E.symbol _, cols_map E.j h⟩⟩
  rw [E.j.map_ρ, map_sum]
  simp_rw [map_smul]
  exact h.2 g j

theorem sing_shift {g} (hg : g p = 1) (x : J → doubled m i) :
    shift g (sing E x) = sing E ((doubled m i).ρ g ∘ x) := by
  funext a b c
  exact congrFun (congrFun
    (((E.j.map_ρ g (x c)).trans (rawWeight_tame p m i hg _)).symm) a) b

/-- Atom coming from one copy of one packet. -/
def atom (f : NF m) (d : Fin 2) :
    (J → (form i f).gl) →ₗ[ℂ] Sheet m J ℂ :=
  (sing E).comp ((put i f d).toLinearMap.compLeft J)

variable {f : NF m} {d : Fin 2}

theorem atom_def (x : J → _) :
    atom E f d x = sing E (put i f d ∘ x) := rfl

theorem atom_mem [Packets] (x) :
    atom E f d x ∈ sheets p m i (algebraMap _ ℂ) t hk ↔ t.AreColumns (form i f).gl x := by
  rw [atom_def, sing_mem]
  refine ⟨fun h => ?_, cols_map _⟩
  have : hear i f d ∘ (put i f d ∘ x) = x := funext fun _ => hear_put ..
  exact this ▸ cols_map _ h

theorem atom_injective [Packets] : Function.Injective (atom (J := J) E f d) := by
  intro x y h
  rw [atom_def, atom_def] at h
  funext c
  rw [← hear_put f d (x c), ← hear_put f d (y c)]
  exact congrArg (hear i f d) (congrFun (sing_injective E h) c)

theorem shift_atom {g} (hg : g p = 1) (x : J → _) :
    shift g (atom E f d x) = atom E f d ((form i f).gl.ρ g ∘ x) := by
  rw [atom_def, atom_def, sing_shift E hg]
  exact congrArg (sing E) (funext fun c => ((put i f d).map_ρ g (x c)).symm)

theorem move_atom {a : Spot} (ha : p ≠ a.prime) (x : J → _) :
    a.move ℂ (atom E f d x) = atom E f d (a.op (form i f).gl ∘ x) := by
  let σ (_ : J) := (form i f).gl
  have hp : a.op (Rep.pi σ) x = a.op (form i f).gl ∘ x :=
    funext fun c => a.map_op _ (form i f).gl (Rep.piProj σ c) x fun _ => rfl
  rw [← hp]
  exact (a.map_op (Rep.pi σ) (raw ℂ (Strip m J ℂ)) (atom (J := J) E f d) x fun _ =>
    (shift_atom E (Modularity.R.single_ne _ ha _) x).symm).symm

theorem move_atom_eq {a : Spot} (ha : p ≠ a.prime) {x : J → (form i f).gl} {z : ℂ}
    (h : ∀ c, a.op (form i f).gl (x c) = z • x c) :
    a.move ℂ (atom E f d x) = z • atom E f d x := by
  rw [move_atom E ha, ← map_smul]
  exact congrArg _ (funext h)

variable (t)

section Active

/-- If a packet is seen it has invariants at the kernel level. -/
def audible (e : Entry) : Prop := e.gl.Fixed t.ker ≠ ⊥

theorem audible_of {e : Entry} {x} (hx : t.AreColumns e.gl x) (ne : x ≠ 0) :
    audible t e := by
  intro h
  obtain ⟨y, rfl⟩ := (t.areColumns_iff _).mp hx
  refine ne (funext fun c => Submodule.mem_bot ℂ |>.mp ?_)
  rw [← h]
  exact t.hom_mem_fixed y _

/-- Active packets; with a predicate (such as residual). -/
def active (P : Entry → Prop) (m i : ℕ) : Set (NF m) :=
  {f | audible t (form i f) ∧ P (form i f)}

variable [Packets]

theorem active_finite (P : Entry → Prop) (m i : ℕ) :
    (active t P m i).Finite :=
  (packets_fixed_finite _ _ _ t.ker_open).subset fun _ h => h.1

noncomputable instance activeFintype (P : Entry → Prop) (m i : ℕ) :
    Fintype (active t P m i) :=
  (active_finite t P m i).fintype

abbrev Keys (P : Entry → Prop) (m i : ℕ) := (active t P m i) × Fin 2

variable {t} {P : Entry → Prop}

def snap (x : (k : Keys t P m i) → J → (form i k.1.val).gl) :
    J → doubled m i :=
  ∑ k : Keys t P m i, put i k.1.val k.2 ∘ x k

theorem sing_snap (x : (k : Keys t P m i) → J → (form i k.1.val).gl) :
    sing E (snap x) = ∑ k : Keys t P m i, atom E k.1.val k.2 (x k) := by
  rw [snap, map_sum]
  rfl

theorem hear_snap (x : (k : Keys t P m i) → J → (form i k.1.val).gl)
    (k : Keys t P m i) (c) :
    hear i k.1.val k.2 (snap x c) = x k c := by
  rw [snap, Finset.sum_apply, map_sum, Fintype.sum_eq_single k]
  · exact hear_put ..
  · intro l h
    exact hear_put_ne (fun e => h (Prod.ext (Subtype.ext (Prod.mk.inj e).1.symm)
      (Prod.mk.inj e).2.symm)) _

theorem hear_snap_off (x : (k : Keys t P m i) → J → (form i k.1.val).gl)
    (h : f ∉ active t P m i) (c) :
    hear i f d (snap x c) = 0 := by
  rw [snap, Finset.sum_apply, map_sum]
  refine Finset.sum_eq_zero fun l _ => hear_put_ne (fun e => ?_) _
  exact h ((Prod.mk.inj e).1.symm ▸ l.1.prop)

theorem sing_mem_span {M : Submodule ℂ (Sheet m t.IX ℂ)}
    (h : ∀ (g : NF m) (e : Fin 2) (x), t.AreColumns (form i g).gl x → atom E g e x ∈ M)
    {x} (hx : t.AreColumns (doubled m i) x) :
    sing E x ∈ M := by
  let y (k : Keys t (fun _ => True) m i) := hear i k.1.val k.2 ∘ x
  have : x = snap y := by
    funext c
    apply doubled_ext
    intro g e
    by_cases hg : g ∈ active t (fun _ => True) m i
    · exact (hear_snap y (⟨g,hg⟩,e) c).symm
    · rw [hear_snap_off y hg]
      have he : hear i g e ∘ x = 0 := by
        by_contra ne
        exact hg ⟨audible_of t (cols_map _ hx) ne, trivial⟩
      exact congrFun he c
  rw [this, sing_snap]
  exact M.sum_mem fun k _ => h _ _ _ (cols_map _ hx)

end Active
variable {t}

/-! ## Cokernel -/

private theorem precoker {q : Primes} (hp : p ≠ q) {N : ℕ} (hN : N ≠ 0)
    (hq : q.val ≡ 1 [MOD N]) (hkN : Kp N ≤ t.ker)
    {x} (hx : x ∈ sheets p m i (algebraMap _ ℂ) t hk) :
    ∃ y : t.IX → doubled m i, sing E y =
      (Spot.tAt q).move ℂ x - ((q.val : ℂ)^i * (1 + q.val ^ (m+1))) • x := by
  obtain ⟨hs,hc⟩ := (mem_ww_iff ..).mp hx
  obtain ⟨b,hb⟩ := (t.areColumns_iff _).mp hc
  have hm j := (rawWeight p m i).Fixed_anti hkN
    (show (fun y r => x y r j) ∈ (rawWeight p m i).Fixed t.ker from
      (congrFun hb j) ▸ t.hom_mem_fixed b _)
  choose y hy using fun j => E.cokernel hN hq (hs j) (hm j)
  refine ⟨y,?_⟩
  funext a b c
  change E.j (y c) a b = _
  rw [hy, rawWeight_column_opT hp]
  rfl

theorem saturated_of_atoms [Packets] [GLq.Hecke] [FrobeniusDensity]
    {ρ : Res p} {s : Signs} (ht : Signed p t s) (hρ : ρ.Good)
    {M : Submodule ℂ (Sheet m t.IX ℂ)} (ha : Absorbs ρ s M)
    (h : ∀ (g : NF m) (e : Fin 2) (x), t.AreColumns (form i g).gl x → atom E g e x ∈ M) :
    sheets p m i (algebraMap _ ℂ) t hk ≤ M := by
  intro x hx
  obtain ⟨N,hN,hkN,q,hq,hp,hab,he,hne⟩ := auxiliary ht hρ ha
  let z := (q.val : ℂ)^i * (1 + q.val ^ (m+1))
  have hz : Red p z 2 := by
    have r : Red p q.val 1 := he ▸ Red.natCast ..
    simpa [one_add_one_eq_two] using (r.pow i).mul ((Red.one p).add (r.pow (m+1)))
  obtain ⟨y,hy⟩ := precoker E hp.ne hN hq hkN hx
  refine hab z ?_ x ?_
  · rw [Spot.center, Int.cast_natCast, hz.close_iff (Red.val _)]
    exact Ne.symm hne
  · rw [show _ = sing E y from hy.symm]
    apply sing_mem_span E h
    rw [← sing_mem E (hk := hk), hy]
    exact sub_mem (Spot.Usable.sheets_move (a := .tAt q) (t := t) (p := p) (s := s) hp ht hx) (Submodule.smul_mem _ _ hx)

/-! ## Signed columns -/

variable {s : Signs} {ρ : Res p}

/-- Columns for the signed multiplicity. -/
structure Allowed (p : Primes) (s : Signs) (t : Test ℂ GLAd)
    (e : Entry) (x : t.IX → e.gl) : Prop where
  cols : t.AreColumns e.gl x
  eigen (q) : s q ≠ 0 → ∀ c, opW e.gl q (x c) = -pick p q (s q) e • x c

abbrev Piece (p : Primes) (s : Signs) (t : Test ℂ GLAd) (e : Entry) :=
  t.Eigen e.gl (constraints p s e)

/-- One key in PacketLabels contributes one Piece; summing both copies gives
twice the signed multiplicity on each residual audible packet. -/
abbrev PacketLabels (ρ : Res p) (t : Test ℂ GLAd) (m i : ℕ) :=
  Keys t (fun e => e.Residual ρ) m i

def readCols (p : Primes) (s : Signs) (t : Test ℂ GLAd) (e : Entry) :
    Piece p s t e →ₗ[ℂ] (t.IX → e.gl) :=
  (LinearMap.pi (t.columnLinear e.gl)).comp (Piece p s t e).subtype

variable {e : Entry}

theorem allowed_read (b : Piece p s t e) : Allowed p s t e (readCols p s t e b) := by
  change Allowed _ _ _ _ (t.column b.val)
  refine ⟨t.ρ_column b.val, fun q hq => ?_⟩
  exact (t.mem_Eigen_iff ..).mp b.prop
    (single q (GLq.W q), -pick p q (s q) e) ⟨q,hq,rfl⟩

theorem Allowed.express {x} (h : Allowed p s t e x) :
    ∃ b, readCols p s t e b = x := by
  obtain ⟨u,rfl⟩ := (t.areColumns_iff _).mp h.cols
  refine ⟨⟨u,(t.mem_Eigen_iff ..).mpr ?_⟩,rfl⟩
  rintro _ ⟨q,hq,rfl⟩
  exact h.eigen q hq

abbrev Stage (ρ : Res p) (s : Signs) (t : Test ℂ GLAd) (m i : ℕ) :=
  (k : PacketLabels ρ t m i) → Piece p s t (form i k.1.val)

variable [Packets]

theorem pieceFinite : Module.Finite ℂ (Piece p s t e) :=
  have := t.finiteHom e.gl_ai.adm
  Module.Finite.of_injective _ (Piece p s t e).subtype_injective

def play (ρ : Res p) (s : Signs) (t : Test ℂ GLAd) :
    Stage ρ s t m i →ₗ[ℂ] Sheet m t.IX ℂ :=
  ∑ k : PacketLabels ρ t m i, (atom E k.1.val k.2).comp
    ((readCols p s t _).comp (LinearMap.proj k))

theorem play_apply (x : Stage ρ s t m i) :
    play E ρ s t x = ∑ k : PacketLabels ρ t m i, atom E k.1.val k.2 (readCols p s t _ (x k)) := by
  rw [play, LinearMap.sum_apply]
  rfl

theorem play_injective : Function.Injective (play E ρ s t) := by
  intro x y h
  let col (a : Stage ρ s t m i) : (k : PacketLabels ρ t m i) →
      t.IX → (form i k.1.val).gl := fun k => readCols p s t _ (a k)
  have hs : snap (col x) = snap (col y) := by
    apply sing_injective E
    rw [sing_snap, sing_snap]
    rwa [play_apply, play_apply] at h
  funext k
  refine Subtype.ext (t.column_ext fun c => ?_)
  change col x k c = col y k c
  rw [← hear_snap (col x) k c, ← hear_snap (col y) k c, hs]

/-- The desired characteristic-zero space. -/
def clean (ρ : Res p) (s : Signs) (t : Test ℂ GLAd) : Submodule ℂ (Sheet m t.IX ℂ) :=
  LinearMap.range (play E ρ s t)

theorem play_mem (x : Stage ρ s t m i) : play E ρ s t x ∈ clean E ρ s t :=
  LinearMap.mem_range_self _ _

theorem atom_clean (hf : (form i f).Residual ρ)
    {x} (hx : Allowed p s t (form i f) x) :
    atom E f d x ∈ clean E ρ s t := by
  classical
  by_cases hz : x = 0
  · rw [hz, map_zero]; exact zero_mem _
  let k : PacketLabels ρ t m i := (⟨f,audible_of t hx.cols hz,hf⟩,d)
  obtain ⟨b,rfl⟩ := hx.express
  refine ⟨Pi.single k b, ?_⟩
  rw [play_apply, Fintype.sum_eq_single k, Pi.single_eq_same]
  intro l ne
  rw [Pi.single_eq_of_ne ne, map_zero, map_zero]

theorem clean_induction {P : Sheet m t.IX ℂ → Prop}
    (z : Sheet m t.IX ℂ) (hz : z ∈ clean E ρ s t)
    (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (one : ∀ g : NF m, (form i g).Residual ρ → ∀ d x, Allowed p s t (form i g) x →
      P (atom E g d x)) :
    P z := by
  obtain ⟨x,rfl⟩ := hz
  rw [play_apply]
  exact Finset.sum_induction _ _ add zero fun k _ =>
    one k.1.val k.1.property.2 k.2 _ (allowed_read _)

theorem clean_le : clean E ρ s t ≤ sheets p m i (algebraMap _ ℂ) t hk :=
  fun z hz => clean_induction E z hz (zero_mem _) (fun _ _ => add_mem)
    (fun _ _ _ _ h => (atom_mem ..).mpr h.cols)

theorem Plain.eval {q : Primes} (hq : Plain p s t q) {x} (hx : t.AreColumns e.gl x) (j) :
    opT e.gl q (x j) = e.T q • x j ∧ opS e.gl q (x j) = e.S q • x j := by
  have h := hx.fixedAt hq.ker j
  refine ⟨e.T_gl h, ?_⟩
  by_cases hz : x j = 0
  · rw [hz, map_zero, smul_zero]
  exact e.S_gl (e.good_of_gl fun hbot => hz ((Submodule.mem_bot ℂ).mp (hbot ▸ h))) _

theorem Plain.atom_t {q} (hq : Plain p s t q) {x} (hx : t.AreColumns (form i f).gl x) :
    (Spot.tAt q).move ℂ (atom E f d x) = (form i f).T q • atom E f d x :=
  move_atom_eq E (a := .tAt q) hq.ne (fun c => (hq.eval hx c).1)

theorem Plain.atom_s {q} (hq : Plain p s t q) {x} (hx : t.AreColumns (form i f).gl x) :
    (Spot.sAt q).move ℂ (atom E f d x) = (form i f).S q • atom E f d x :=
  move_atom_eq E (a := .sAt q) hq.ne (fun c => (hq.eval hx c).2)

def Spot.pitch (p : Primes) (s : Signs) (e : Entry) : Spot → ℂ
  | .tAt q => e.T q
  | .sAt q => e.S q
  | .wAt q => -pick p q (s q) e

theorem move_eq_pitch (ht : Signed p t s) {x} (hx : Allowed p s t (form i f) x)
    {a : Spot} (ha : a.Usable p s t) :
    a.move ℂ (atom E f d x) = a.pitch p s (form i f) • atom E f d x := by
  cases a with
  | tAt => exact Plain.atom_t E ha hx.cols
  | sAt => exact Plain.atom_s E ha hx.cols
  | wAt q => exact move_atom_eq E (ha.ne ht) (hx.eigen _ ha)

theorem clean_move (ht : Signed p t s) (a : Spot) (ha : a.Usable p s t)
    (x) (hx : x ∈ clean E ρ s t) :
    a.move ℂ x ∈ clean E ρ s t := by
  refine clean_induction E (P := fun y => a.move ℂ y ∈ clean E ρ s t) x hx ?_ ?_ ?_
  · simp
  · intro z w hz hw
    rw [map_add]
    exact add_mem hz hw
  · intro g hg d y hy
    rw [move_eq_pitch E ht hy ha]
    exact Submodule.smul_mem _ _ (atom_clean E hg hy)

/-- Sign-root calculation needed when observing W. -/
def Tuned (ρ : Res p) (s : Signs) : Prop :=
  ∀ e : Entry, e.Residual ρ → ∀ q, s q ≠ 0 →
    Close p (pick p q (s q) e) (s q) ∧
    ∀ v, opS e.gl q v = pick p q (s q) e ^ 2 • v

omit [Packets] in
theorem tuned_zero (ρ : Res p) : Tuned ρ 0 := by simp [Tuned]

omit [Packets] in
theorem Tuned.close (h : Tuned ρ s) (he : e.Residual ρ) :
    ∀ᶠ a in observe s, Close p (a.pitch p s e) (a.center ρ s) := by
  refine observe_iff.mpr ⟨?_,?_,?_⟩
  · filter_upwards [he] with q hq
    simpa [Spot.pitch, Spot.center] using hq.1.close (Red.val _)
  · filter_upwards [he] with q hq
    simpa [Spot.pitch, Spot.center] using hq.2.close (Red.one p)
  · intro q hq
    simpa [Spot.pitch, Spot.center] using (h e he q hq).1.neg

omit [Packets] in
theorem Tuned.other (h : Tuned ρ s) (ht : Signed p t s)
    (he : e.Residual ρ) {q} (hq : s q ≠ 0) :
    ¬Close p (pick p q (s q) e) ((Spot.wAt q).center ρ s) := by
  intro hc
  have hc' := (h e he q hq).1.symm.trans hc
  rw [Spot.center, (Red.intCast p _).close_iff (Red.intCast _ _), Int.cast_neg] at hc'
  have hs : (s q : ZMod p) ^ 2 = 1 := by rw [← Int.cast_pow, ht.sign q hq, Int.cast_one]
  have h2 : (2 : ZMod p) = 0 := by linear_combination (s q : ZMod p) * hc' - 2 * hs
  exact (ht.odd q hq).not_ge (Nat.le_of_dvd (by decide)
    ((CharP.cast_eq_zero_iff (ZMod p) p 2).mp (by simpa)))

/-! ## Saturation of the clean space -/

variable {M : Submodule ℂ (Sheet m t.IX ℂ)}

private theorem residual_of_gap (ht : Signed p t s) (ha : Absorbs ρ s M)
    {x} (hx : t.AreColumns (form i f).gl x) (gap : atom E f d x ∉ M) :
    (form i f).Residual ρ := by
  obtain ⟨h,h',-⟩ := observe_iff.mp ha
  filter_upwards [h,h',eventually_plain ht] with q hq hq' hPlain
  constructor
  · rw [(Red.val _).iff, ← Int.cast_natCast]
    by_contra hbad
    exact gap (hq _ hbad _ (by rw [hPlain.atom_t E hx, sub_self]; exact zero_mem _))
  · rw [(Red.one p).iff, ← Int.cast_one]
    by_contra hbad
    exact gap (hq' _ hbad _ (by rw [hPlain.atom_s E hx, sub_self]; exact zero_mem _))

variable [GLq.Hecke]

private theorem signed_absorb (ht : Signed p t s) (ha : Absorbs ρ s M) (h : Tuned ρ s)
    (hm : clean E ρ s t ≤ M) (hf : (form i f).Residual ρ)
    {x} (hx : t.AreColumns (form i f).gl x) :
    atom E f d x ∈ M := by
  let z (q) := pick p q (s q) (form i f)
  suffices ∀ U : Set Primes, U.Finite → U ⊆ Function.support s →
      ∀ y, t.AreColumns (form i f).gl y →
      (∀ q, s q ≠ 0 → q ∉ U → ∀ c, opW _ q (y c) = -z q • y c) →
      atom E f d y ∈ M by
    exact this _ ht.finite le_rfl _ hx (fun _ hs hu => (hu hs).elim)
  intro U hu
  induction U, hu using Set.Finite.induction_on with
  | empty =>
    intro _ y hy key
    exact hm (atom_clean E hf ⟨hy, fun q hs => key q hs (by simp)⟩)
  | @insert q U _ _ ih =>
    intro hU y hy key
    obtain ⟨hs,hU⟩ := Set.insert_subset_iff.mp hU
    change s q ≠ 0 at hs
    have hu : (Spot.wAt q).Usable p s t := hs
    let W := opW (form i f).gl
    let y' := W q ∘ y - z q • y
    have e : atom E f d y' =
        (Spot.wAt q).move ℂ (atom E f d y) - z q • atom E f d y := by
      rw [move_atom E (hu.ne ht), ← map_smul, ← map_sub]
      rfl
    have hy' : t.AreColumns (form i f).gl y' := by
      have hym := (atom_mem E (d := d) (hk := Signed_le ht) y).mpr hy
      rw [← atom_mem E (d := d) (hk := Signed_le ht), e]
      exact sub_mem (hu.sheets_move ht hym) (Submodule.smul_mem _ _ hym)
    apply (observe_iff.mp ha).2.2 q hs (z q) (h.other ht hf hs)
    rw [← e]
    refine ih hU y' hy' ?_
    intro l hl hn c
    change W l (W q (y c) - z q • y c) = -z l • (W q (y c) - z q • y c)
    rw [map_sub, map_smul]
    by_cases eq : l = q
    · subst l
      have ee : W q (W q (y c)) = z q ^ 2 • y c :=
        (GLq.Hecke.W_W (hy.fixedAt (ht.iw q hs) c)).trans ((h _ hf q hs).2 _)
      rw [ee, sq, ← smul_smul, neg_smul, smul_sub, neg_sub]
    · have el : W l (y c) = -z l • y c := key l hl (by simpa [eq]) _
      have com : Commute (W q) (W l) :=
        hu.commute (b := .wAt l) hl (form i f).gl
      rw [← Module.End.mul_apply, ← com.eq, Module.End.mul_apply, el,
        map_smul, smul_sub, smul_comm (z q)]

variable [FrobeniusDensity]

theorem clean_saturated (ht : Signed p t s) (hρ : ρ.Good) (h : Tuned ρ s)
    (hm : clean E ρ s t ≤ M) (ha : Absorbs ρ s M) :
    sheets p m i (algebraMap _ ℂ) t hk ≤ M := by
  refine saturated_of_atoms E ht hρ ha ?_
  intro g d x hx
  by_contra gap
  have hf := residual_of_gap E ht ha hx gap
  exact gap (signed_absorb E ht ha h hm hf hx)

variable [SymbolLifting]

/-- Clean lifting: lift primary symbols back up, landing in the desired
space at any specified finite list of specializations. -/
theorem lift
    {R S : Type} [CommRing R] [CommRing S] {cs : ℤ_[p] →+* R} {cs' : ℤ_[p] →+* S}
    {t : Test R GLAd} (ht : Signed p t s) {hk : t.H ≤ K}
    (hρ : ρ.Good) (h : Tuned ρ s)
    (f : R →+* S) (hf : f.comp cs = cs') (hs : Function.Surjective f)
    {I : Type} [Finite I] (j : I → R →+* ℂ) (hj : ∀ r, (j r).comp cs = algebraMap _ _)
    {y} (hy : y ∈ band ρ s m i cs' (t.map f) hk) :
    ∃ x ∈ sheets p m i cs t hk, changeBy f x = y ∧
      ∀ r, changeBy (j r) x ∈ clean E ρ s (t.map (j r)) :=
  lift_clean ht hρ f hf hs j hj _
    (fun r => clean_move E (ht.map (j r)))
    (fun r _ => clean_saturated E (ht.map (j r)) hρ h) hy


theorem liftBar
    {S : Type} [CommRing S]
    {t : Test (OBar p) GLAd} (ht : Signed p t s) {hk : t.H ≤ K}
    (hρ : ρ.Good) (h : Tuned ρ s)
    (f : OBar p →+* S) (hs : Function.Surjective f)
    {y} (hy : y ∈ band ρ s m i (f.comp (algebraMap _ _)) (t.map f) hk) :
    ∃ x ∈ sheets p m i (algebraMap _ _) t hk, changeBy f x = y ∧
      changeBy (oToC p) x ∈ clean E ρ s (t.map (oToC p)) := by
  obtain ⟨x,hx,ex,l⟩ := lift E ht hρ h f rfl hs (fun _ : Unit => oToC p) (fun _ => rfl) hy
  exact ⟨x,hx,ex,l ()⟩

omit [GLq.Hecke] [FrobeniusDensity] [SymbolLifting]

/-! ## Dimensions -/

theorem audible_signed (hne : signedMult p t s e ≠ 0) : audible t e := by
  have : Module.Finite ℂ (Piece p s t e) := pieceFinite
  have : Nontrivial (Piece p s t e) := Module.finrank_pos_iff.mp (Nat.pos_of_ne_zero hne)
  obtain ⟨b,hb⟩ := exists_ne (0 : Piece p s t e)
  exact audible_of t (t.ρ_column b.val)
    (fun h => hb (Subtype.ext (t.column_ext (congrFun h))))

omit [Packets] in
theorem finsum_equals {A B M : Type} [Fintype A] [AddCommMonoid M]
    {w : B → M} {j : A → B} (hj : Function.Injective j)
    (hs : Function.support w ⊆ Set.range j) :
    ∑ᶠ b, w b = ∑ a, w (j a) := by
  rw [← finsum_eq_sum_of_fintype, ← finsum_mem_range hj, finsum_mem_def,
    Set.indicator_eq_self.mpr hs]

abbrev Seen (ρ : Res p) (t : Test ℂ GLAd) (m i : ℕ) :=
  active t (fun e => e.Residual ρ) m i

theorem signed_support :
    Function.support (mass ρ (signedMult p t s) m i) ⊆ Seen ρ t m i := by
  intro g hg
  change mass _ _ _ _ g ≠ 0 at hg
  rw [mass] at hg
  split at hg
  · exact ⟨audible_signed hg, ‹_›⟩
  · contradiction

theorem signed_finite : Function.HasFiniteSupport (mass ρ (signedMult p t s) m i) :=
  (active_finite ..).subset signed_support

theorem stage_finrank :
    Module.finrank ℂ (Stage ρ s t m i) =
      2 * ∑ᶠ g, mass ρ (signedMult p t s) m i g := by
  unfold Stage
  let : ∀ k : PacketLabels ρ t m i, Module.Free ℂ (Piece p s t (form i k.1.val)) :=
    fun k => Module.Free.of_divisionRing ℂ (Piece p s t (form i k.1.val))
  rw [@Module.finrank_pi_fintype ℂ _ _ _ _ _ _ _ _ (fun _ => pieceFinite), Fintype.sum_prod_type,
    finsum_equals (j := fun g : Seen ρ t m i => g.val) Subtype.val_injective
      (by rw [Subtype.range_coe]; exact signed_support),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  change (∑ _ : Fin 2, signedMult p t s (form i g.val)) = _
  rw [mass, ite_eq_left g.2.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rfl

theorem clean_finrank :
    Module.finrank ℂ (clean E ρ s t) = 2 * ∑ᶠ g, mass ρ (signedMult p t s) m i g :=
  (LinearEquiv.ofInjective _ (play_injective E)).finrank_eq.symm.trans stage_finrank

theorem stage_finite : Module.Finite ℂ (Stage ρ s t m i) :=
  Module.Finite.pi (h := fun _ => pieceFinite)

theorem clean_finite : Module.Finite ℂ (clean E ρ s t) :=
  haveI : Module.Finite ℂ (Stage ρ s t m i) := stage_finite
  Module.Finite.equiv (LinearEquiv.ofInjective _ (play_injective E))

end OAI.NumberTheory.Transcendence.Modularity.Pat.Pulse

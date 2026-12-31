module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger.Encore
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ambient
public import OAI.NumberTheory.Langlands.LatticeModifications.Tori.Approx

/-!
A stability theorem for families of track trajectories. Works simultaneously
for contact (two points) and uniform approximation on analytic charts.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger

open Tori Filter

variable {p : Nat.Primes} {Z : Type}
local notation "U" => (FrameC p)ˣ
local notation "I" => (Z → (FrameC p)ˣ)

/-- Uniformly closed multiplicative conditions on frame functions. -/
structure Sustains (H : Subgroup I) : Prop where
  fixed (x) : (fun _ => x) ∈ H
  closed (x) : (∀ d, ∃ y ∈ H, ∀ s, trim d (x s) = trim d (y s)) → x ∈ H

variable {H : Subgroup (Z → (FrameC p)ˣ)}

/-- All higher overtones belong to H. H itself need not be stable
under Frobenius! -/
def high (H : Subgroup I) (b : ℤ) : Subgroup I where
  carrier := {x | ∀ k ≥ b, (fun s => (FF ^ k) (x s)) ∈ H}
  one_mem' := by intro k _; simp only [Pi.one_apply, map_one]; exact H.one_mem
  mul_mem' {x y} hx hy k hk := by
    simp only [Pi.mul_apply, map_mul]
    exact H.mul_mem (hx k hk) (hy k hk)
  inv_mem' {x} hx k hk := by
    simp only [Pi.inv_apply, map_inv]
    exact H.inv_mem (hx k hk)

variable {b : ℤ}

lemma audible {x} (hx : x ∈ high H b) {k} (hk : b ≤ k) :
    (fun s => (FF ^ k) (x s)) ∈ H := hx k hk

lemma Sustains.high_fixed (h : Sustains H) (x) : (fun _ => x) ∈ high H b :=
  fun _ _ => h.fixed _

lemma sustain_lang {α : Type} (f : α → α) (x w : α → I)
    (he : ∀ i s, x i s = FF (x (f i) s) * w i s)
    (e : ℝ) (hpos : 0 < e)
    (hearly : ∀ i, ∃ c, ∀ s, trim e (x i s) = trim e c)
    (h : Sustains H) (hw : ∀ i, w i ∈ high H b) (i) :
    x i ∈ high H b := by
  intro k hk
  apply h.closed
  intro d
  obtain ⟨n,hn⟩ : ∃ n : ℕ, d ≤ (p.val : ℝ) ^ (k + (n : ℤ)) * e := by
    have hp : 1 < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
    have ht : Tendsto (fun n : ℕ => (p.val : ℝ) ^ (k + (n : ℤ)) * e) atTop atTop := by
      simp_rw [zpow_add₀ (by positivity : (p.val : ℝ) ≠ 0), zpow_natCast]
      exact ((tendsto_pow_atTop_atTop_of_one_lt hp).const_mul_atTop
        (by positivity)).atTop_mul_const hpos
    exact (ht.eventually (eventually_ge_atTop d)).exists
  induction n generalizing i k with
  | zero =>
    obtain ⟨c,hc⟩ := hearly i
    refine ⟨_, h.fixed ((FF ^ k) c), fun s => ?_⟩
    exact trim_antitone (by simpa using hn) ((trim_FF_zpow k).mpr (hc s))
  | succ n ih =>
    rw [show k + (n.succ : ℤ) = k + 1 + (n : ℤ) by omega] at hn
    obtain ⟨y,hy,hy'⟩ := ih (f i) (k+1) (by omega) hn
    refine ⟨_, H.mul_mem hy (audible (hw i) hk), fun s => ?_⟩
    rw [he, map_mul, ← MulAut.mul_apply, ← zpow_add_one, map_mul, hy', Pi.mul_apply,
      map_mul]

lemma mem_pointwise_prod {α : Type} {s : Finset α} (f : α → I)
    (hf : ∀ i, f i ∈ H) :
    (fun z => ∏ i ∈ s, f i z) ∈ H := by
  simp_rw [← Finset.prod_apply]
  exact H.prod_mem (fun i _ => hf i)

def pale (e : ℝ) (x : U) : Prop := trim e x = trim e pu

lemma pale.red {e : ℝ} (he : 0 < e) {x : U} (hx : pale e x) :
    red x = Witt.Laurent.pu p _ := by
  rw [←red_pu]
  ext
  exact sub_eq_zero.mp (by simpa using Witt.Frame.red_eq_zero he (trim_iff.mp hx))

/-- Ambient normality and shallow law, required for Coil. -/
def Tuned (p : Nat.Primes) : Prop :=
  ∀ e > 0, ∀ x : (FrameC p)ˣ, pale e x →
    Coil.Normal x (Coil.tail x) ∧ trim e (Coil.tail x) = trim e 1

variable (h : Sustains H)

include h

lemma tail_high (ht : Tuned p) {e : ℝ} (he : 0 < e) {x : I}
    (hp : ∀ s, pale e (x s)) (hx : x ∈ high H b) :
    (fun s => Coil.tail (x s)) ∈ high H b := by
  refine sustain_lang id (fun _ : Unit => _) (fun _ s => (Coil.pTag p).z / x s)
    ?_ e he ?_ h ?_ ()
  · intro i s
    simpa only [←FF_ft, zpow_one] using (ht e he _ (hp s)).1.lang
  · exact fun _ => ⟨1, fun s => (ht e he _ (hp s)).2⟩
  · exact fun _ => (high H b).div_mem (h.high_fixed _) hx

lemma load_heard (ht : Tuned p) {e : ℝ} (he : 0 < e) {x : I}
    (hp : ∀ s, pale e (x s)) (hx : x ∈ high H b) {k} (hk : b ≤ k) :
    (fun s => Coil.load (x s) k) ∈ H := by
  simp only [Coil.load, ←FF_ft]
  exact H.mul_mem (h.fixed _) (audible (tail_high h ht he hp hx) hk)

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {l : S.Scope p} {J : Type}
variable {L : S.Ledger J} (T : l.Stop J) {B : Finset Nat.Primes}

/-- Disk of input tags. -/
structure Notes (H : Subgroup I) (b : ℤ) (z : Z → S.Leg → U) : Prop where
  pale : ∃ e > 0, ∀ s i, Ledger.pale e (z s i)
  high (i) : (fun s => z s i) ∈ Ledger.high H b

variable {z : Z → S.Leg → (FrameC p)ˣ} (hz : Notes H b z)

omit h in
lemma Notes.clean (hz : Notes H b z) (s) : Clean (z s) := by
  obtain ⟨_,he,hp⟩ := hz.pale
  exact fun i => pale.red he (hp s i)

omit h in
lemma Notes.parts (hz : Notes H b z) (c : S.Leg → Cochar S.n S.Emb)
    (t : Finset S.Leg) (σ j) :
    (fun s => (∏ i ∈ t, factors c (z s) i) σ j) ∈ Ledger.high H b := by
  simp only [Finset.prod_apply, factors, powv]
  exact mem_pointwise_prod _ (fun i => (Ledger.high H b).zpow_mem (hz.high i) _)

section
variable [DiagLaw] [DiagApprox]
variable (hok : L.OK B)
include hok hz

lemma tip_high (σ j) :
    (fun s => L.tip T (z s) σ j) ∈ high H b := by
  obtain ⟨e,he,hp⟩ := hz.pale
  refine sustain_lang (fun σ => l.perm.symm σ) (fun σ s => L.tip T (z s) σ j)
    (fun σ s => (∏ i, factors (L.c T) (z s) i) σ j) ?_ e he ?_ h
    (fun σ => hz.parts (L.c T) _ σ j) σ
  · intro σ s
    exact congrFun (congrFun (tip_isEnd T hok (hz.clean s)).closed.symm σ) j
  · intro σ
    refine ⟨powv pu (- L.D T) σ j, fun s => ?_⟩
    have heq := DiagApprox.eq (tip_isEnd T hok (hz.clean s)) (isEnd_pu (goodD T hok)) (hp s)
    exact congrFun (congrFun heq σ) j

lemma path_high (v σ j) :
    (fun s => L.path T (z s) (L.tip T (z s)) v σ j) ∈ high H b := by
  exact (high H b).div_mem (tip_high h T hz hok σ j) (hz.parts (L.c T) _ σ j)


lemma nonscalar_heard (d u) (hk : b ≤ (Cursor.main (T.a.arr T.s) p d u).1) (a) :
    (fun s => L.nonscalar T FF (z s) (L.tip T (z s)) d u a) ∈ H := by
  let c := Cursor.main (T.a.arr T.s) p d u
  let v := a.1.side c.2.1 c.2.2
  have hb (v) := H.zpow_mem (audible (path_high h T hz hok v
    ((l.perm ^ c.1).symm (S.idxEmb a.2.2)) a.2.1) hk) a.1.sign
  obtain ⟨part, i, j⟩ := a
  cases part <;> exact hb v

end

omit h in
structure Bass (p : Nat.Primes) (b : ℤ) (d : S.Dial) (u : ℝ) : Prop where
  loc : b ≤ after p (Cursor.base d) u
  mid (i) : b ≤ after p (d.t₂ i) u
  end_ (i) : b ≤ after p (d.t₃ i) u
  extra (i : S.Leg) : b ≤ after p (d.extra (.inl i)) u

include hz

lemma coil_heard (ht : Tuned p) {d u} (hb : Bass p b d u) :
    (fun s => Coil.main d (Sum.elim (z s) (fun _ => 1)) u) ∈ H := by
  apply mem_pointwise_prod (fun i s => Coil.leg d i (z s i) u)
  intro i
  obtain ⟨e,he,hp⟩ := hz.pale
  have hs (r : ℝ) (hk : b ≤ after p r u) : (fun s => Coil.single (z s i) r u) ∈ H :=
    H.div_mem (load_heard h ht he (fun s => hp s i) (hz.high i) hk) (h.fixed _)
  exact H.mul_mem (H.mul_mem (hs _ (hb.mid i)) (hs _ (hb.end_ i)))
    (H.pow_mem (hs _ (hb.extra i)) _)

lemma tone_heard [DiagLaw] [DiagApprox] (ht : Tuned p) (hok : L.OK B)
    {d u} (hb : Bass p b d u) (a) :
    (fun s => L.tone T d (z s) u a) ∈ H :=
  H.mul_mem (coil_heard h hz ht hb)
    (nonscalar_heard h T hz hok d u hb.loc a)

omit h hz

lemma bass_below (p : Nat.Primes) (d : S.Dial) (x : ℝ) :
    ∃ b, ∀ u ≤ x, Bass p b d u := by
  have hs (r : ℝ) : ∀ᶠ b in atBot, ∀ u ≤ x, b ≤ after p r u := by
    filter_upwards [eventually_le_atBot (after p r x)] with b hb u hu
    apply hb.trans
    exact (after_le _).mpr (((after_le _).mp (le_refl (after p r u))).trans_le (by gcongr))
  apply Eventually.exists (f := atBot)
  filter_upwards [hs (Cursor.base d), eventually_all.mpr (fun i => hs (d.t₂ i)),
    eventually_all.mpr (fun i => hs (d.t₃ i)),
    eventually_all.mpr (fun i => hs (d.extra (.inl i)))] with b a m e r u hu
  exact ⟨a u hu, fun i => m i u hu, fun i => e i u hu, fun i => r i u hu⟩

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger

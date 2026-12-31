module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tori.HeightGuard
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Shares
public import OAI.NumberTheory.Langlands.LatticeModifications.Locale

/-!
# Safe label motion for an increasing target diagonal

The flag estimate is preserved by small changes of marking. Use
the open label chart to pass from fitting a single label (up to noise)
to uniform fitting on a neighborhood; here "fitting" means diagonal
at all finite places up to a small change at the target prime.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

open Langlands

open _root_.NumberField Tori Langlands.MGL Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {q : Nat.Primes}

@[expose] public def WentUp (q : Nat.Primes) {n : ℕ} (z : Fin n → Idele F) :=
  (∀ w : InfinitePlace F, ∀ i, Idele.eval w.toPlace (z i) = 1) ∧
  ∀ v : FinPlace F, v.p = q → Monotone fun i => ‖(Idele.eval v.toPlace (z i)).val‖

variable (m : S.Scope q)

private def body (w : m.Window) :=
  Offset.adel w.1 * insertPrime (m.localize w.2.1)

private def Allow (q : Nat.Primes) (g : S.Ink) :=
  ∀ v : FinPlace F, v.p = q → opSize ((eval v.toPlace g)⁻¹.val - 1) < 1

private lemma allowed : ∀ᶠ g : S.Ink in 𝓝 1, Allow q g := by
  unfold Allow
  refine (eventually_all_finite (FinPlace.finite_over F q)).mpr ?_
  intro v _
  have t := (MGL.continuous_eval v.toPlace (n:=S.n)).tendsto 1
  rw [map_one] at t
  exact t.eventually opNoise

private lemma embodied {w : m.Window} (hw : Allow q (m.body w))
    {a : S.Ink} (ha : S.Writable ∅ a)
    {z} (hz : WentUp q z) : Level (a * m.body w) z := by
  intro v
  cases v with
  | infinite v =>
    apply holdsLine_fixed
    rw [show (fun i => Idele.eval (.infinite v) (z i)) = 1 from funext (hz.1 v),map_one,
      mul_one,one_mul]
  | finite v =>
    rw [map_mul]
    by_cases e : v.p = q
    · exact holdsLine_bend _ _ (hw v e)
        (by rw [mul_inv_cancel_right]; exact ha v (by simp)) _ (hz.2 v e)
    apply holdsLine_fixed
    rw [body,map_mul,eval_insertPrime,factorsPrime,dite_eq_right e,mul_one,
      show eval (.finite v) (Offset.adel _) = 1 from rfl,mul_one]
    obtain ⟨x,hx⟩ := ha v (by simp)
    rw [← hx,← map_mul,← map_mul,mul_comm]

variable [Fit] [HaveLocale]

private lemma patch (d : AutoSpace S.n F) {U} (hU : U ∈ 𝓝 (1 : m.Window)) :
    ∃ a, S.Writable ∅ a ∧ m.view (toAuto a) '' U ∈ 𝓝 d := by
  let := m.action
  have ok := m.geometry_OK
  have one : m.view d 1 = d := (m.viewArch d 1).trans (by simp)
  have := ok.topGroup
  have n : m.view d '' (Inv.inv ⁻¹' interior U) ∈ 𝓝 d := by
    rw [show 𝓝 d = 𝓝 (m.view d 1) by rw [one]]
    refine (ok.openMap d).image_mem_nhds ((continuous_inv.tendsto _)
      (by rw [inv_one]; exact interior_mem_nhds.mpr hU))
  obtain ⟨x,ex⟩ := toAuto_surjective d
  obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace F))
  obtain ⟨_,⟨w,hw,e⟩,_,⟨γ,rfl⟩,a,ha,rfl⟩ :=
    mem_closure_iff_nhds.mp (Fit.dense _ (Set.singleton_nonempty v.toPlace) x)
      _ (continuous_toAuto.tendsto _ (ex.symm ▸ n))
  refine ⟨a, fun v _ => ha _ (by simp),?_⟩
  rw [toAuto_rat_mul] at e
  have eu : m.view (toAuto a) w⁻¹ = d := by
    rw [← e,ex]
    exact (ok.act ..).trans (by rw [mul_inv_cancel]; exact one)
  exact eu ▸ (ok.openMap _).image_mem_nhds (mem_interior_iff_mem_nhds.mp hw)


omit [Fit] in
private lemma uncork (a : S.Ink) (w : m.Window) :
    m.view (m.view (toAuto a) w) (1,1,w.2.2⁻¹) = toAuto (a * m.body w) := by
  let := m.action
  refine (m.geometry_OK.act ..).trans ?_
  rw [show w * (1,1,w.2.2⁻¹) = (w.1,w.2.1,1) from Prod.ext (mul_one _)
    (Prod.ext (mul_one _) (mul_inv_cancel _))]
  rw [body,← mul_assoc,toAuto_mul,toAuto_mul]
  exact m.geometry_OK.blur_one _

public lemma safe_up {I : Type*} {u : Filter I} {Z}
    {T} (t : IsCompact T) (h : ∀ᶠ i in u, age (Z i) ∈ T ∧ WentUp q (Z i)) :
    m.Safe u Z := by
  intro K k
  refine k.induction_on (p:=fun D => ∃ C, IsCompact C ∧
    ∀ᶠ i in u, ∀ d ∈ D, ∃ v, (diag (Z i))⁻¹ • m.view d (1,1,v) ∈ C) ?_ ?_ ?_ ?_
  · exact ⟨_,isCompact_empty, .of_forall fun _ _ => False.elim⟩
  · rintro _ _ s ⟨C,c,h⟩
    exact ⟨_,c,h.mono fun _ e d hd => e d (s hd)⟩
  · rintro _ _ ⟨_,c,h⟩ ⟨_,c',h'⟩
    refine ⟨_,c.union c', ?_⟩
    filter_upwards [h,h'] with _ h h' d
    rintro (hd|hd)
    · exact (h d hd).imp fun _ => Or.inl
    · exact (h' d hd).imp fun _ => Or.inr

  intro d _
  obtain ⟨B,b,nb⟩ := exists_compact_mem_nhds (1 : S.Ink)
  let U := {w | m.body w ∈ B ∧ Allow q (m.body w)}
  have c : Continuous m.body := .mul (by fun_prop)
    (continuous_insertPrime.comp (m.localize_homeo.continuous.comp continuous_snd.fst))
  have n := c.tendsto 1
  rw [show m.body 1 = 1 by simp [body]] at n
  obtain ⟨a,w,patch⟩ := m.patch d (U:=U) (n (inter_mem nb allowed))
  obtain ⟨C,c,guard⟩ := traffic t (b.image (continuous_const.mul continuous_id :
    Continuous (fun x => a * x)))
  refine ⟨_, mem_nhdsWithin_of_mem_nhds patch, _, c, ?_⟩
  filter_upwards [h] with i
  rintro ⟨h,up⟩ _ ⟨w',⟨b',allow⟩,rfl⟩
  refine ⟨w'.2.2⁻¹,?_⟩
  rw [uncork,← toAuto_mul]
  exact guard _ ⟨_,b',rfl⟩ _ h (m.embodied allow w up)

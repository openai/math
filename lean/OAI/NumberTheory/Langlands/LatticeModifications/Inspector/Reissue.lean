module

public import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Spires

/-!
# Reissue vacancy pages from any genuine envelopes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Inspector


open KH Supply PIT Emission Filter _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place
open scoped _root_.Topology Ac
set_option autoImplicit false
attribute [local instance] Podium.minusQ

variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0,0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {b : Foundry B S} {s : b.Shop}
  {m : Actual B p} {l : S.Scope p} {H : Fleet B.rates p}
  {h : m.Warranty s l H}
  {I : Type} {U : UFrame I}

open Emolument Filigree

private lemma Deciphers.again {d w M a u ε} (up : 0 < u) (ep : 0 < ε)
    (read : Deciphers h d w M a u (ε/2))
    {M'} (le : rdist M M' * (B.fuel S).ribbon w / Cloud.normalize d / u ≤ ε/2) :
    Deciphers h d w M' a u ε := by
  obtain ⟨x,t,P,left,right⟩ := read
  refine ⟨x,t,P,?_,right.trans (half_le_self ep.le)⟩
  let v := Cloud.normalize d
  let σ := m.stamp h.polished.back h.tuned v.property w
  have gap : rdist (σ.sp M) (σ.sp M') / v / u ≤ ε/2 := by
    rw [rdist_comm, rdist, σ.gap_sp, σ.gap_sp, ← mul_add,
      show σ.factor = (B.fuel S).ribbon w from m.stamp_factor .., mul_comm]
    exact le
  refine le_trans ?_ ((add_le_add left gap).trans (add_halves ε).le)
  change rdist x (σ.sp M') / v / u ≤ rdist x (σ.sp M) / v / u + _
  rw [← add_div, ← add_div]
  gcongr
  · exact v.property.le
  · exact rdist_triangle ..

namespace Theatre

variable {y : ℕ → S.QuakeShape} {T : Theatre h U y} {G : Legend.Patch l}
    {x : Qty} {d : ℝ}

omit [QLinear B.N] in
lemma Under.trans {v v' v'' : Matter T.r d}
    (a : T.Under x v v') (b : T.Under x v' v'') : T.Under x v v'' := by
  intro A n m ε ep
  filter_upwards [a A n m _ (half_pos ep), b A n m _ (half_pos ep)] with i hv hw
  exact (gap_triangle ..).trans ((add_le_add hv hw).trans (le_of_eq (by ring)))

private lemma near (s : T.Seasoned G) {v v' : Matter T.r d}
    (a : T.Under x v v') (b : T.Under x v' v)
    {A n} (m : OrdMark T.sta x A n) (ε : ℝ) (ep : 0 < ε) :
    ∀ᶠ i in U.f,
      0 < T.sta.unit n i ∧
      rdist (v i (A i)) (v' i (A i)) * (B.fuel S).ribbon (wordAt (T.r i) (A i)) /
        Cloud.normalize d / T.sta.unit n i ≤ ε := by
  have dp := (Cloud.normalize d).2
  filter_upwards [a A n m _ (half_pos (mul_pos ep dp)),
    b A n m _ (half_pos (mul_pos ep dp)), (s.badges m).2] with i hv hw ok
  rw [← ok.1] at ok
  have up : 0 < T.sta.unit n i :=
    ok.2.symm ▸ (mul_pos ((B.fuel S).ribbon_pos _) (Terrain.unit_pos ..))
  refine ⟨up, (div_le_iff₀ up).mpr ((div_le_iff₀ dp).mpr ?_)⟩
  rw [ok.2]
  exact (mul_le_mul_of_nonneg_right (add_le_add hv hw)
    ((B.fuel S).ribbon_pos _).le).trans (le_of_eq (by ring))

variable {v v' : ℕ+ → Matter T.r d}

lemma attests_again (s : T.Seasoned G)
    (a : ∀ n, T.Under x (v n) (v' n))
    (b : ∀ n, T.Under x (v' n) (v n))
    {k} (att : Attests h T.r U T.f x v k) :
    Attests h T.r U T.f x v' k := by
  intro A n m ε ep
  filter_upwards [att A n m _ (half_pos ep)] with j h
  filter_upwards [h, near s (a j) (b j) m _ (half_pos ep)] with i r l
  exact r.again l.1 ep l.2

lemma Matures.again (s : T.Seasoned G)
    (a : ∀ n, T.Under x (v n) (v' n))
    (b : ∀ n, T.Under x (v' n) (v n))
    {o z} {p₀ : 0 < d} {le : d ≤ T.W}
    (mv : T.Matures o z x p₀ le v) :
    T.Matures o z x p₀ le v' where
  ascending e := (b _).trans ((mv.ascending e).trans (a _))
  horizontal := by
    intro A n m ε ep
    filter_upwards [mv.horizontal A n m _ (half_pos ep)] with j h
    filter_upwards [h, near s (b j) (a j) m _ (half_pos ep)] with i r l
    refine le_trans ?_ ((add_le_add l.2 r).trans (add_halves ε).le)
    rw [← add_div, ← add_div, ← add_mul]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (rdist_triangle ..) ((B.fuel S).ribbon_pos _).le)
      (Cloud.normalize d).2.le) l.1.le
  attests := attests_again s a b mv.attests
  pin _ att := mv.pin _ (attests_again s b a att)

variable {e : T.Exposure} {P : Province l}
    {r : ℕ+ → Rate T} {c c' : ℕ+ → (e.vigil P).Copy}
    {o : Ribbon m.outpost S} {z : ℚ} {p₀ : 0 < d} {le : d ≤ T.W}

lemma Matures.reissue (s : T.Seasoned G) (slots : T.f.slots = {T.j})
    (auth : (e.vigil P).Authorized)
    (earn : ∀ n, Earned e P (r n) (c n))
    (earn' : ∀ n, Earned e P (r n) (c' n))
    (mv : T.Matures o z x p₀ le (fun n => vacancy (e.vigil P) d (c n))) :
    T.Matures o z x p₀ le (fun n => vacancy (e.vigil P) d (c' n)) :=
  mv.again s
    (fun n => Earned.under s.setup slots auth (earn n) (earn' n) (fun _ _ => le_rfl) x d)
    (fun n => Earned.under s.setup slots auth (earn' n) (earn n) (fun _ _ => le_rfl) x d)

end Theatre
end OAI.NumberTheory.Langlands.LatticeModifications.Inspector

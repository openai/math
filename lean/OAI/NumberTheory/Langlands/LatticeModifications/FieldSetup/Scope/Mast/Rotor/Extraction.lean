module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Mast.Rotor.Roof
public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.Camp.Wind.Arc
public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.Plain
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.PathAct

/-!
# Extraction via shunt and majorants
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Mast.Rotor

open MGL Gale Tags.String

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {X : Sheet p} {P r : ℝ} {N : ℕ}
  {y : ℕ → S.QuakeShape} {v : Venue l y} {Z : Finset ℕ}
  {k : Z} {a : l.Mast} {z : S.Timbre p} {c : ℕ}
  {o : a.Rotor z (v.quake k) c} {solo : ∀ i : Z, i = k}
  {b : v.Pose Z} {u : a.U z}
  {rain : v.Pose Z → ℝ} {allowed : Set (v.Pose Z)}
  {w : Arrays S Z} {n n₀ : ℕ} {H ε C K : ℝ}

open Wall

variable [MatchAPI]

private lemma accent {root : Root a z} (good : root.Good 0 0)
    (d : AutoSpace S.n F) (g : (a.scene z).Path X.A)
    (hy : g.Harbor r N) (hr : r ≤ 1) (j : l.J) :
    ∃ ξ, root.Accent X 1 r N (fun s => Seat.go (d,g.strings s ()) j) ξ := by
  let q := a.cue z
  let v : Venue l (fun _ => q.shape) := ⟨fun _ => q.tag⟩
  let w : Viewlet l (fun _ => q.shape) Unit :=
    ⟨fun _ => 0, fun _ => a.side, fun _ => a.neutral⟩
  have sees : w.Sees v (a.scene z) := .refl
  let h := g.move (fun _ => j)
  let go : X.Pt → a.Seat z := fun s => Seat.go (d,g.strings s ()) j
  have acc := Canopy.Good.accent_path sees (i := ()) good go h
    (g.harbor_move _ hy) (fun _ => rfl)
  exact ⟨_, acc.mono hr le_rfl le_rfl⟩

private lemma tested {B t : ℕ} {root : Root a z} (good : root.Good 0 0)
    {roof : o.Roof} (h : roof.Works solo b root B P N)
    (f : Forecast v Z rain allowed w H P ε N)
    (cl : ClimateAt rain allowed ε n n₀ b)
    (hP : B ≤ P) (ht : t + c ≤ n₀) (hN : t ≤ N) :
    Tests (fun d x => (roof.wind solo b).shade f (d,x)) t 1 ((1+Gale.level w)*B) := by
  let wind := roof.wind solo b
  have hp : 0 ≤ P := (Nat.cast_nonneg _).trans hP
  have adm {d} {x : a.String z} (hd : d ∈ S.levels t) (hx : x.Bounded t) :
      (roof.camp solo b).pose (d,x) ∈ allowed :=
    cl.admits rfl ((o.tier solo b hd hx).mono ht)
  constructor
  · intro d hd
    refine ⟨-(ε*H+Gale.level w*P), fun x hx => ?_⟩
    exact (abs_le.mp (wind.estimate f cl h.good (h.good.cost_le hp w) (adm hd hx))).1.trans
      (sub_le_self _ (cl.nonneg _))
  · intro d x j
    have he : l.view d (1,j,1) = (Seat.go (d,x) j⁻¹).1 := by
      let := l.action
      change (1 : MGL S.n (Adele F))⁻¹ • (MulOpposite.op j • ((Offset.adel 1)⁻¹ • d)) =
        MulOpposite.op j⁻¹⁻¹ • d
      simp
    rw [he]
    exact wind.shade_go f (d,x) j⁻¹
  · intro d hd X g r hr hg _ hx s _
    have hr' : B*r ∈ Set.Icc 0 P :=
      ⟨mul_nonneg (Nat.cast_nonneg _) hg.nonneg,
       (mul_le_of_le_one_right (Nat.cast_nonneg _) hr).trans hP⟩
    rw [mul_assoc]
    refine wind.majorant f cl h.good hr' (fun u => (d,g.strings u ()))
      (fun u => adm hd (hx u)) (fun j => ?_) s
    obtain ⟨_, acc⟩ := accent good d g (hg.mono le_rfl hN) hr j
    exact h.accent ⟨hg.nonneg,hr⟩ (fun _ _ => rfl) acc

lemma extraction : Extraction l := by
  intro Z w B r
  refine ⟨max 1 (B*max 1 r), zero_lt_one.trans_le (le_max_left ..), ?_⟩
  intro P hP
  have hp := (le_max_right ..).trans hP
  have hp' : B ≤ P :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (le_max_left ..)).trans hp
  have hp0 := (Nat.cast_nonneg _).trans hp'
  refine ⟨(1+Gale.level w)*B,P+Gale.level w*P+1,
    mul_nonneg (add_nonneg zero_le_one (level_nonneg _)) (Nat.cast_nonneg _), ?_⟩
  intro y v k solo a z c o pum t rain allowed H ε n n₀ N ht hN f b cl
  obtain ⟨root,good⟩ : ∃ root : Root a z, root.Good 0 0 := Canopy.exists_plain _
  obtain ⟨roof,h⟩ := pum.roof solo b (good.mono zero_le_one le_rfl) hp
    ((le_max_left ..).trans hN)
  exact ⟨_,tested good h f cl hp' ht ((le_max_right ..).trans hN),
    (roof.wind solo b).recovery f cl h.good (h.good.cost_le hp0 w) hp0 le_rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Mast.Rotor

module

public import OAI.NumberTheory.RankCircuits.LT.Base.Units
public import OAI.NumberTheory.RankCircuits.LT.Amp.Finite

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {r : Row}
variable {p : Nat.Primes}

def Spot.ballU (v : Spot K r) : Subgroup v.Fˣ :=
  if r = none then ⊥ else v.intU

def B.ballU (K : Type) [Field K] [NumberField K] (r : Row) : Subgroup (B K r)ˣ :=
  if r = none then ⊥ else intU K r

abbrev Place.ballU (v : Place K) := v.spot.ballU

namespace Spot

@[simp] lemma ballU_none (v : Spot K none) : v.ballU = ⊥ := by simp [ballU]
lemma ballU_some (v : Spot K (some p)) : v.ballU = v.intU := by simp [ballU]

lemma ballU_compact (v : Spot K r) : IsCompact (v.ballU : Set v.Fˣ) := by
  cases r
  · simp
  rw [ballU_some]; exact v.intU_compact

lemma ballU_open (v : Spot K (some p)) : IsOpen (v.ballU : Set v.Fˣ) := by
  rw [ballU_some]; exact v.intU_open

end Spot

namespace B

@[simp] lemma ballU_none : ballU K none = ⊥ := by simp [ballU]
lemma ballU_some : ballU K (some p) = intU K (some p) := by simp [ballU]

lemma ballU_compact : IsCompact (ballU K r : Set (B K r)ˣ) := by
  cases r
  · simp
  rw [ballU_some]; exact intU_compact

lemma ballU_open : IsOpen (ballU K (some p) : Set (B K (some p))ˣ) := by
  rw [ballU_some]; exact intU_open

abbrev spotU (K : Type) [Field K] [NumberField K] (r : Row) :
    Bank (B K r)ˣ (fun v : Spot K r => v.Fˣ) where
  get v := v.readU
  send v := v.postU
  std v := v.ballU
  compact_std := Spot.ballU_compact
  open_std := by simp
  get_send v x := Units.ext (v.read_post x.val)
  get_send_of_ne h x := Units.ext (Spot.read_post_of_ne h x.val)
  ext h := Units.ext (ext_spot fun v => congrArg Units.val (h v))
  fill x _ := mkU x
  tendsto' := by
    intro α l f g
    rw [tendstoU]; simp

lemma ballU_iff {x : (B K r)ˣ} :
    x ∈ ballU K r ↔ ∀ v : Spot K r, v.readU x ∈ v.ballU := by
  cases r
  · simp only [ballU_none, Spot.ballU_none, Subgroup.mem_bot]
    exact ⟨by rintro rfl; simp, fun h => (spotU K none).ext fun v => by rw [map_one]; exact h v⟩
  simp only [ballU_some, Spot.ballU_some, intU_iff]

lemma ballU_late : ∀ᶠ r in cofinite, ballU K r = intU K r :=
  cofinite_row.mpr (Eventually.of_forall fun _ => ballU_some)

end B

lemma Place.ballU_late : ∀ᶠ v : Place K in cofinite, v.ballU = v.intU :=
  Place.cofinite_iff.mpr (cofinite_row.mpr (Eventually.of_forall fun _ v => v.ballU_some))

namespace Ade
variable (K)

abbrev rowU : Bank (Ade K)ˣ (fun r => (B K r)ˣ) where
  get := getU
  send := postU
  std := B.ballU K
  compact_std _ := B.ballU_compact
  open_std := cofinite_row.mpr (Eventually.of_forall fun _ => B.ballU_open)
  get_send _ x := Units.ext (post_apply x.val)
  get_send_of_ne h x := Units.ext (post_apply_of_ne h x.val)
  ext := extU
  fill x h := mkU x ((h.and B.ballU_late).mono fun _ p => p.2 ▸ p.1)
  tendsto' := tendstoU.trans <| and_congr Iff.rfl <| eventually_congr <|
    (tendsto_snd.eventually B.ballU_late).mono fun _ h => by rw [h]

abbrev placeU : Bank (Ade K)ˣ (fun v : Place K => v.Fˣ) where
  get v := v.readU
  send v := v.postU
  std v := v.ballU
  compact_std v := v.spot.ballU_compact
  open_std := Place.cofinite_iff.mpr (cofinite_row.mpr
    (Eventually.of_forall fun _ v => v.ballU_open))
  get_send v x := Units.ext (v.read_post x.val)
  get_send_of_ne h x := Units.ext (Place.read_post_of_ne h x.val)
  ext := extU_place
  fill x h := mkU_place x ((h.and Place.ballU_late).mono fun _ p => p.2 ▸ p.1)
  tendsto' := tendstoU_place.trans <| and_congr Iff.rfl <| eventually_congr <|
    (tendsto_snd.eventually Place.ballU_late).mono fun _ h => by rw [h]

end Ade
end OAI.NumberTheory.RankCircuits.LT

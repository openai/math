module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Shade
public import OAI.NumberTheory.Langlands.LatticeModifications.Flaps
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Wool

import OAI.NumberTheory.Langlands.Tiling
import OAI.NumberTheory.Langlands.LatticeModifications.TrajBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Micro.Giant

/-! # Offset volume bounds applied on pairs -/

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Filter _root_.Topology Mesh ArchGrid

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}


lemma sup_image {α β γ : Type*} [Fintype α] [DecidableEq β] [CompleteLattice γ]
    (g : α → β) (h : β → γ) :
    (Finset.univ.image g).sup h = ⨆ i, h (g i) := by
  rw [Finset.sup_image]
  simp [Finset.sup_eq_iSup]

public theorem Fleet.Shutters.flaps [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
    {f : Fleet R p} (hf : f.Shutters) (ok : S.OkLie) (hk : l.Kinematics) (hh : l.HeightLaws) :
    f.Flaps l := by
  unfold Fleet.Flaps
  intro Q x ε he
  obtain ⟨_,_,up⟩ := hf.upper S ok x he
  obtain ⟨μ,_,k,hk',lo⟩ := hf.lower S ok x he
  refine ⟨k,hk',?_⟩
  intro n B
  obtain ⟨c,hc,cmp⟩ := (self_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0) |>
    eventually_mem_set.mpr |>.and
      ((ok.chartAt_ok x.style).toLocal.compact_cube.filter_mono nhdsWithin_le_nhds)).exists
  change 0 < c at hc
  obtain ⟨n',tier⟩ := l.tier_offset n cmp
  obtain ⟨b,hb,bnd⟩ := hh.song_bound B n'
  have small : ∀ᶠ m in Micro.growing, x.side m ≤ c/2 :=
    Micro.via_big fun _ hm => (hm.side_small x).eventually
      (mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (half_pos hc)))
  filter_upwards [up,lo (hb.trans_le (le_max_left b B)),Micro.giant,Micro.wrap hc,
    Micro.wrap hb,small]
    with m u low hm hmc hmb side' ℓ side
  have le : ℓ ≤ c := side.2.trans (max_le (by growth [hm,hmc]) (by linarith only [side']))
  obtain ⟨li,lo⟩ := low side
  classical
  let g := sample Q x m ℓ μ (S.chartAt x.style) S.chart
  refine ⟨Finset.univ.image g, ?_, ?_, ?_⟩
  · intro g' hg
    obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hg
    exact li.mem i
  · exact (Nat.cast_le.mpr (Finset.card_image_le.trans_eq Finset.card_univ)).trans li.card

  intro _ _ _ _ _ _ _ _ D hD q y hy s t ht hB a ha
  replace ha := ha.trans (le_max_right b B)
  let T h := ((y.site s).offset h).songs t m
  have bound h (hm' : h ∈ (S.chartAt x.style).cube ℓ) j r : (T h j r).Bounded b :=
    bnd (y.offset h) (tier y hy h ((S.chartAt x.style).cube_mono
      le hm')) hB s m j r
  have clear h (hm' : h ∈ (S.chartAt x.style).cube ℓ) j r :
      (T h j r).Sane ∧ (T h j r).Bounded m.coarse :=
    ⟨hk.song_sane _ ht .., (bound h hm' j r).mono (by
      growth unfold [Micro.coarse,Micro.bandwidth] [hm,hmb])⟩
  have arr : RealArray S x ℓ (max b B) g (fun i => T (g i) none) :=
    ⟨li.mem,fun _ _ _ => clear _ (li.mem _) ..,
      fun _ => (bound _ (li.mem _) ..).mono (le_max_left ..),
      fun _ _ _ _ => ⟨1,zero_lt_one,hk.song_offset ..⟩⟩
  constructor
  · intro bits _
    obtain ⟨cap,rk,le⟩ := (u side hD).coverChip bits (fun i : (S.chartAt x.style).cube ℓ => i.val)
      (fun i => T i) (fun i => i.property)
      (fun i j _ _ => ⟨i.property,j.property,clear _ i.property _,clear _ j.property _,
        hk.song_offset _ _ _ _ _ _⟩) a
    exact ⟨cap,rk,fun h hm => le ⟨h,hm⟩⟩

  · intro bits hs H hH
    rw [sup_image]
    exact (lo hD).chip bits hs (fun i => T (g i)) arr (fun _ _ _ => clear _ (li.mem _) _) ha hH
  · intro H hH
    rw [sup_image]
    exact (lo hD).scanner _ arr (fun _ => clear _ (li.mem _) _) ha hH

end OAI.NumberTheory.Langlands.LatticeModifications

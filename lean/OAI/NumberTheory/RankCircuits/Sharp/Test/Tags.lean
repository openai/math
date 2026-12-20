module

public import OAI.NumberTheory.RankCircuits.Sharp.Test.Channel
public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Track

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open Spectrum NumberField

namespace Radio

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {S : Scene} {p : Nat.Primes} {α : Type} [Finite α]
  (u : Radio K S p α)

variable [PrismAPI] (v : FinEmb K p)

def tags (n : ℕ) : u.Channel where
  I := W.branch v 0 ^ n
  stable F U _ x hx := by
    obtain ⟨P,_⟩ := PrismAPI.fine v 0 1 one_pos
    obtain ⟨y,rfl⟩ := (P.mem_branch_self ⟨0,le_rfl⟩ n x).mp hx
    apply (P.mem_branch_self ⟨0,le_rfl⟩ n _).mpr
    rw [← map_pow,P.overMap_eq,u.w.M.oe_scalar_mul]
    exact dvd_mul_right ..
  sat m hm x hx := by
    obtain ⟨P,_⟩ := PrismAPI.fine v 0 1 one_pos
    apply (P.mem_branch_self ⟨0,le_rfl⟩ n _).mpr
    refine P.beta_cancel _ m (by rw [map_natCast]; exact_mod_cast hm.ne') n x ?_
    rw [map_natCast, ← nsmul_eq_mul]
    exact (P.mem_branch_self ⟨0,le_rfl⟩ n _).mp hx

lemma tag_free (x) : (u.tags v 0).port x :=
  (u.tags v 0).full (show W.branch v 0 ^ 0 = _ by simp) x

def tagTrack : u.R.Track where
  port n _ := (u.tags v n).port
  free := u.tag_free v
  all n _ := (u.tags v n).all
  scalar n _ := (u.tags v n).ideal.scalar
  prod m n _ _ := Channel.product _ _ _ (pow_add (W.branch v 0) m n).ge

/-- Tagging throughout an open band. -/
def Tagged (b : Band) (n : ℕ) (x : α → 𝓞 K) :=
  ∀ o : u.R.Point, b.a < o.r → o.r < b.b →
    (u.tagTrack v).port n o.r (o.e (u.hear x))

lemma tagged_iff (b : Band) (n : ℕ) (x : α → 𝓞 K) :
    u.Tagged v b n x ↔
      ∀ F : Frame S, ∀ j : Band, (b.a < j.a ∧ j.b < b.b) →
        u.w.Tag F (F.slab j) v n x := by
  let c := u.tags v n
  constructor
  · rintro h F j ⟨lo,hi⟩
    exact (c.at_hear ..).mp (c.port_stable.cell
      (F.slab_cell j) (Stage.slab_pos ..) isClosed_Icc
      (fun _ hq => ⟨hq.1.le,hq.2.le⟩)
      (fun o ho => h o (lo.trans_le ho.1) (ho.2.trans_lt hi)))
  · intro h o l r
    obtain ⟨a,ha,ha'⟩ := exists_between l
    obtain ⟨d,hd',hd⟩ := exists_between r
    let j : Band := ⟨a,d,b.pos.trans ha,ha'.trans hd'⟩
    exact ((c.at_hear ..).mpr (h Classical.ofNonempty j ⟨ha,hd⟩)).of_band o ha' hd'

end Radio

end OAI.NumberTheory.RankCircuits.Sharp

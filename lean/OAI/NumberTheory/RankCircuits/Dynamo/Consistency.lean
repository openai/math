module
public import OAI.NumberTheory.RankCircuits.Dynamo.Saturation

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo.Zoom
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

namespace Voice

variable {A : Arena topS} [A.BoxCompact] {E : EC.Env} {V : A.Obj} (v : Voice E V)

namespace Quiet

variable {v} {e : Template} {i : ℕˢ} {t : ℝˢ} {M : 𝕜}
  (h : v.Quiet e i t M) {j : ℕˢ}
include h

private theorem clash {a b n} {s}
    (k : j ≤ len i) (peak : Tight M (v.defect e (len i) j t))
    (big : len i ≤ 8*n) (left : a+n ≤ len i) (right : b+n ≤ len i)
    (d : |s-t| ≤ 2*T)
    (relay : ∀ r, r < n → Tight M (v.spread e i t j (a+r)) →
      Tight M (v.defect e (len i) (b+r) s)) : False := by
  have p := h.thick (by trop) k peak
  obtain ⟨r,u,l,_⟩ := p.pick big left
  have q := h.thick d (by xrtrop +cash only [right,u]) (relay r u l)
  obtain ⟨r',u',⟨l',_⟩,_,tiny⟩ := p.pair q big left right
  have z := relay r' u' l'
  unfold Tight at z
  trop over 𝕜 only [tiny,z,h.pos]

theorem consistency (k : j ≤ len i) :
    ¬ Tight M (v.defect e (len i) j t) := by
  intro peak
  obtain ⟨n,big,p⟩ : ∃ n, len i ≤ 8*n ∧ 8*n < len i + 8 := by
    refine ⟨(len i + 7)/8,?_⟩
    standardize; push_cast; omega
  have d : |t-t| ≤ 2*T := by trop
  by_cases g : 2*j ≤ len i
  · have c := tick_bound (k.trans (len_bounds _).2)
    refine h.clash (a:=j) (b:=0) (s:=t+j*tick) k peak big
      (by xrtrop +cash) (by xrtrop +cash) (by trop) ?_
    intro r u z
    rw [show 0+r = j+r-j by xrtrop +cash]
    exact ((h.across d (by xrtrop +cash) (by xrtrop +cash)).2 z).1
      (by xrtrop +cash)
  have c := tick_bound (show len i-j ≤ spanMax by xrtrop +cash)
  refine h.clash (a:=j-n) (b:=len i - n) (s:=t-((len i-j:ℕˢ):ℝˢ)*tick) k peak big
    (by xrtrop +cash) (by xrtrop +cash) (by trop) ?_
  intro r u z
  rw [show len i-n+r = j-n+r+(len i-j) by xrtrop +cash]
  rw [spread_comm] at z
  exact ((h.across d (by xrtrop +cash) k).2 z).2 (by xrtrop +cash)

end Quiet
end Voice
end OAI.NumberTheory.RankCircuits.Dynamo.Zoom

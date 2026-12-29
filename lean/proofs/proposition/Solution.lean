import Target
import Finish

theorem wishpool_disproof : ¬ wishpool_target_prop := fun h => Gap.impossible (h 5 (by decide))
